"""
DSC Bulk PDF Signer
====================
Sign multiple PDF files in one go using a HyperPKI / ePass2003 (HYP2003)
USB DSC token, via its PKCS#11 driver.

WHO THIS IS FOR
---------------
Runs on YOUR Windows PC (or Linux/Mac) where the HyperPKI/ePass2003 driver
is already installed and your token shows up correctly in HyperPKI Token
Manager. This tool talks directly to the token's PKCS#11 library — the same
thing browsers/portals use — so it does NOT need any browser extension.

ONE-TIME SETUP
---------------
1. Install Python 3.10+ from https://python.org (tick "Add to PATH" during
   install on Windows).
2. Open Command Prompt / Terminal and run:
       pip install pyhanko python-pkcs11
3. Find your token's PKCS#11 library file. For HyperPKI / ePass2003 on
   Windows it is usually one of:
       C:\\Windows\\System32\\eps2003csp11.dll
       C:\\Windows\\System32\\hyp2003.dll
       C:\\Windows\\System32\\SEPkcs11.dll
   (Exact name depends on your driver version — check the HyperPKI/ePass
   install folder if these don't exist. The app below also tries to
   auto-detect it.)
4. Plug in your token.
5. Run this app:
       python bulk_pdf_signer.py

WHAT IT DOES
------------
- Lets you pick the PKCS#11 driver file (auto-detected where possible).
- Lists the certificate(s) on your token so you can pick the right one.
- Lets you pick a folder of PDFs (source) and where signed copies go
  (destination) — your originals are never modified.
- Prompts for your token PIN ONCE, then signs every PDF in the folder.
- Shows progress and a clear success/failure report per file.

NOTE ON TESTING
----------------
This was built and syntax-checked without an actual token attached (no
hardware/Windows access in the build environment). Test it on 2-3 files
first. If you hit an error, copy the exact message back and it can be
fixed quickly — PKCS#11 driver quirks vary by token brand/version.
"""

import os
import sys
import glob
import queue
import shutil
import subprocess
import threading
import traceback
import tkinter as tk
from tkinter import filedialog, messagebox, ttk

# --- Third-party imports (installed via pip) --------------------------------
try:
    import pkcs11
    from pkcs11 import Mechanism
except ImportError:
    pkcs11 = None

try:
    from pyhanko.sign import signers, PdfSignatureMetadata
    from pyhanko.sign.pkcs11 import PKCS11Signer, open_pkcs11_session
    from pyhanko.sign.fields import SigFieldSpec
    from pyhanko.sign.signers.pdf_signer import PdfSigner
    from pyhanko.pdf_utils.incremental_writer import IncrementalPdfFileWriter
    from pyhanko.stamp import TextStampStyle
    from pyhanko.pdf_utils.text import TextBoxStyle
    from pyhanko.pdf_utils.font.basic import SimpleFontEngineFactory
    from pyhanko.pdf_utils.layout import (
        SimpleBoxLayoutRule,
        AxisAlignment,
        InnerScaling,
        Margins,
    )
    from asn1crypto import x509 as asn1_x509
except ImportError:
    signers = None

try:
    import fitz  # PyMuPDF — used only to render pages for the position picker
except ImportError:
    fitz = None


# --- Common PKCS#11 library locations to try for auto-detect ---------------
CANDIDATE_LIB_PATHS = [
    r"C:\Windows\System32\eps2003csp11.dll",
    r"C:\Windows\System32\eps2003csp11v2.dll",
    r"C:\Windows\System32\hyp2003.dll",
    r"C:\Windows\System32\SEPkcs11.dll",
    r"C:\Windows\System32\WDPKCS11.dll",
    r"C:\Windows\System32\watchdata\WDPKCS11.dll",
    r"C:\Windows\SysWOW64\eps2003csp11.dll",
    "/usr/lib/pkcs11/eps2003csp11.so",
    "/usr/lib/libeps2003csp11.so",
]


def autodetect_pkcs11_lib():
    for path in CANDIDATE_LIB_PATHS:
        if os.path.isfile(path):
            return path
    return None


class PositionPicker(tk.Toplevel):
    """
    Shows a page of a PDF and lets the user drag a rectangle marking where
    the signature should be placed. Converts the dragged rectangle (in
    on-screen pixels) into PDF point coordinates (bottom-left origin, as
    PDF requires) and exposes them via .result_box / .result_page.
    """

    MAX_DISPLAY_W = 800
    MAX_DISPLAY_H = 950

    def __init__(self, parent, pdf_path, initial_page=None):
        super().__init__(parent)
        self.title("Click and drag to select signature position")
        self.pdf_path = pdf_path
        self.doc = fitz.open(pdf_path)
        self.page_index = (
            initial_page if initial_page is not None else self.doc.page_count - 1
        )
        self.zoom = 1.0
        self.page_width_pts = 0
        self.page_height_pts = 0
        self.result_box = None
        self.result_page = None
        self.rect_id = None
        self.start_x = None
        self.start_y = None
        self.tk_img = None

        top = ttk.Frame(self)
        top.pack(fill="x")
        ttk.Label(top, text="Page:").pack(side="left", padx=(8, 2), pady=6)
        self.page_var = tk.IntVar(value=self.page_index + 1)
        self.page_spin = ttk.Spinbox(
            top,
            from_=1,
            to=self.doc.page_count,
            width=5,
            textvariable=self.page_var,
            command=self._on_page_change,
        )
        self.page_spin.pack(side="left")
        ttk.Label(top, text=f"of {self.doc.page_count}").pack(side="left", padx=(2, 15))
        ttk.Label(
            top,
            text="Drag a box where the signature should appear, then click Confirm.",
        ).pack(side="left")

        self.canvas = tk.Canvas(self, bg="#dddddd")
        self.canvas.pack(fill="both", expand=True)
        self.canvas.bind("<ButtonPress-1>", self._on_press)
        self.canvas.bind("<B1-Motion>", self._on_drag)
        self.canvas.bind("<ButtonRelease-1>", self._on_release)

        btns = ttk.Frame(self)
        btns.pack(fill="x")
        ttk.Button(btns, text="Confirm Position", command=self._confirm).pack(
            side="left", padx=6, pady=6
        )
        ttk.Button(btns, text="Cancel", command=self.destroy).pack(side="left")

        self._render_page()
        self.grab_set()

    def _render_page(self):
        page = self.doc[self.page_index]
        page_rect = page.rect
        zoom_w = self.MAX_DISPLAY_W / page_rect.width
        zoom_h = self.MAX_DISPLAY_H / page_rect.height
        self.zoom = min(zoom_w, zoom_h)
        mat = fitz.Matrix(self.zoom, self.zoom)
        pix = page.get_pixmap(matrix=mat)
        self.page_width_pts = page_rect.width
        self.page_height_pts = page_rect.height

        img_data = pix.tobytes("ppm")
        self.tk_img = tk.PhotoImage(data=img_data)
        self.canvas.config(width=pix.width, height=pix.height)
        self.canvas.delete("all")
        self.canvas.create_image(0, 0, anchor="nw", image=self.tk_img)
        self.rect_id = None
        self.start_x = None
        self.start_y = None

    def _on_page_change(self):
        self.page_index = self.page_var.get() - 1
        self._render_page()

    def _on_press(self, event):
        self.start_x, self.start_y = event.x, event.y
        if self.rect_id:
            self.canvas.delete(self.rect_id)
        self.rect_id = self.canvas.create_rectangle(
            event.x, event.y, event.x, event.y, outline="red", width=2
        )

    def _on_drag(self, event):
        if self.rect_id is not None:
            self.canvas.coords(self.rect_id, self.start_x, self.start_y, event.x, event.y)

    def _on_release(self, event):
        pass  # final coords already tracked via canvas.coords

    def _confirm(self):
        if self.rect_id is None or self.start_x is None:
            messagebox.showerror("No selection", "Drag a box on the page first.")
            return
        x1, y1, x2, y2 = self.canvas.coords(self.rect_id)
        # If the user just clicked (no real drag), make a sensible default box
        if abs(x2 - x1) < 5 or abs(y2 - y1) < 5:
            cx, cy = (x1 + x2) / 2, (y1 + y2) / 2
            x1, x2 = cx - 90, cx + 90
            y1, y2 = cy - 22, cy + 22

        px1 = min(x1, x2) / self.zoom
        px2 = max(x1, x2) / self.zoom
        # Flip Y: canvas/image origin is top-left, PDF origin is bottom-left
        py1 = self.page_height_pts - max(y1, y2) / self.zoom
        py2 = self.page_height_pts - min(y1, y2) / self.zoom

        self.result_box = (round(px1, 1), round(py1, 1), round(px2, 1), round(py2, 1))
        self.result_page = self.page_index
        self.destroy()


class PdfPreviewWindow(tk.Toplevel):
    """
    Read-only preview of a (signed) PDF page, so you can see exactly how the
    signature looks before/after trusting the whole batch. Also offers a
    button to open the file in the system's default PDF viewer for a full
    look (including the "Signature is valid" check, which only a real PDF
    reader can do).
    """

    MAX_DISPLAY_W = 800
    MAX_DISPLAY_H = 950

    def __init__(self, parent, pdf_path, initial_page=0):
        super().__init__(parent)
        self.title(f"Preview — {os.path.basename(pdf_path)}")
        self.pdf_path = pdf_path
        self.doc = fitz.open(pdf_path)
        self.page_index = max(0, min(initial_page, self.doc.page_count - 1))
        self.zoom = 1.0
        self.tk_img = None

        top = ttk.Frame(self)
        top.pack(fill="x")
        ttk.Label(top, text="Page:").pack(side="left", padx=(8, 2), pady=6)
        self.page_var = tk.IntVar(value=self.page_index + 1)
        ttk.Spinbox(
            top,
            from_=1,
            to=self.doc.page_count,
            width=5,
            textvariable=self.page_var,
            command=self._on_page_change,
        ).pack(side="left")
        ttk.Label(top, text=f"of {self.doc.page_count}").pack(side="left", padx=(2, 15))
        ttk.Button(
            top, text="Open in system PDF viewer", command=self._open_external
        ).pack(side="right", padx=8)

        self.canvas = tk.Canvas(self, bg="#dddddd")
        self.canvas.pack(fill="both", expand=True)

        self._render_page()

    def _render_page(self):
        page = self.doc[self.page_index]
        rect = page.rect
        zoom_w = self.MAX_DISPLAY_W / rect.width
        zoom_h = self.MAX_DISPLAY_H / rect.height
        self.zoom = min(zoom_w, zoom_h)
        mat = fitz.Matrix(self.zoom, self.zoom)
        pix = page.get_pixmap(matrix=mat)
        img_data = pix.tobytes("ppm")
        self.tk_img = tk.PhotoImage(data=img_data)
        self.canvas.config(width=pix.width, height=pix.height)
        self.canvas.delete("all")
        self.canvas.create_image(0, 0, anchor="nw", image=self.tk_img)

    def _on_page_change(self):
        self.page_index = self.page_var.get() - 1
        self._render_page()

    def _open_external(self):
        try:
            if sys.platform.startswith("win"):
                os.startfile(self.pdf_path)  # noqa: S606 (Windows-only helper)
            elif sys.platform == "darwin":
                subprocess.Popen(["open", self.pdf_path])
            else:
                subprocess.Popen(["xdg-open", self.pdf_path])
        except Exception as e:
            messagebox.showerror("Could not open file", str(e))


class BulkSignerApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("DSC Bulk PDF Signer")
        self.geometry("720x560")
        self.resizable(True, True)

        self.pkcs11_lib_path = tk.StringVar(value=autodetect_pkcs11_lib() or "")
        self.source_folder = tk.StringVar()
        self.dest_folder = tk.StringVar()
        self.pin = tk.StringVar()
        self.reason = tk.StringVar(value="Approved")
        self.location = tk.StringVar(value="Nizamabad")
        self.status_queue = queue.Queue()

        self.session = None
        self.cert_choices = []  # list of (label, cert_obj)
        self.all_token_certs = []  # all parsed asn1crypto Certificates found on the token
        self.selected_cert_index = tk.IntVar(value=-1)

        # Signature position, picked visually on the first PDF and then
        # reused (same page number + same point coordinates) for every
        # other PDF in the batch.
        self.sig_page = None   # 0-indexed page number
        self.sig_box = None    # (x1, y1, x2, y2) in PDF points
        self.sig_position_label = tk.StringVar(value="Not set — click 'Pick Signature Position' below")

        self.signer_name = tk.StringVar(value="")
        self.font_size = tk.IntVar(value=14)

        self._build_ui()
        self.after(200, self._poll_queue)

    # ------------------------------------------------------------------ UI
    def _build_ui(self):
        pad = {"padx": 10, "pady": 6}

        # --- Step 1: PKCS11 driver ---
        f1 = ttk.LabelFrame(self, text="Step 1 — Token driver (PKCS#11 library)")
        f1.pack(fill="x", **pad)
        ttk.Entry(f1, textvariable=self.pkcs11_lib_path, width=70).pack(
            side="left", padx=8, pady=8, fill="x", expand=True
        )
        ttk.Button(f1, text="Browse...", command=self._browse_lib).pack(
            side="left", padx=8
        )

        # --- Step 2: Connect + PIN ---
        f2 = ttk.LabelFrame(self, text="Step 2 — Connect to token")
        f2.pack(fill="x", **pad)
        ttk.Label(f2, text="Token PIN:").pack(side="left", padx=8, pady=8)
        ttk.Entry(f2, textvariable=self.pin, show="*", width=20).pack(
            side="left", padx=4
        )
        ttk.Button(f2, text="Connect & Load Certificates", command=self._connect).pack(
            side="left", padx=10
        )

        # --- Step 3: Certificate list ---
        f3 = ttk.LabelFrame(self, text="Step 3 — Choose signing certificate")
        f3.pack(fill="both", **pad)
        self.cert_listbox = tk.Listbox(f3, height=4)
        self.cert_listbox.pack(fill="x", padx=8, pady=8)
        self.cert_listbox.bind("<<ListboxSelect>>", self._on_cert_select)

        # --- Step 4: Folders ---
        f4 = ttk.LabelFrame(self, text="Step 4 — Select PDFs")
        f4.pack(fill="x", **pad)

        row1 = ttk.Frame(f4)
        row1.pack(fill="x", padx=8, pady=4)
        ttk.Label(row1, text="Source folder (unsigned PDFs):", width=28).pack(
            side="left"
        )
        ttk.Entry(row1, textvariable=self.source_folder, width=45).pack(
            side="left", fill="x", expand=True
        )
        ttk.Button(row1, text="Browse...", command=self._browse_source).pack(
            side="left", padx=6
        )

        row2 = ttk.Frame(f4)
        row2.pack(fill="x", padx=8, pady=4)
        ttk.Label(row2, text="Destination folder (signed copies):", width=28).pack(
            side="left"
        )
        ttk.Entry(row2, textvariable=self.dest_folder, width=45).pack(
            side="left", fill="x", expand=True
        )
        ttk.Button(row2, text="Browse...", command=self._browse_dest).pack(
            side="left", padx=6
        )

        row3 = ttk.Frame(f4)
        row3.pack(fill="x", padx=8, pady=4)
        ttk.Label(row3, text="Reason:", width=10).pack(side="left")
        ttk.Entry(row3, textvariable=self.reason, width=20).pack(side="left", padx=4)
        ttk.Label(row3, text="Location:", width=10).pack(side="left", padx=(20, 0))
        ttk.Entry(row3, textvariable=self.location, width=20).pack(
            side="left", padx=4
        )

        # --- Step 5: Signature position (picked once, reused for all files) ---
        f5pos = ttk.LabelFrame(
            self, text="Step 5 — Signature position (set once, applied to every PDF)"
        )
        f5pos.pack(fill="x", **pad)
        ttk.Button(
            f5pos, text="Pick Signature Position...", command=self._pick_position
        ).pack(side="left", padx=8, pady=8)
        ttk.Label(f5pos, textvariable=self.sig_position_label).pack(
            side="left", padx=10
        )

        # --- Step 6: Appearance (plain name / date / time, bigger font) ---
        f6app = ttk.LabelFrame(
            self, text="Step 6 — Signature appearance (name, date, time only)"
        )
        f6app.pack(fill="x", **pad)
        ttk.Label(f6app, text="Name to show:", width=14).pack(
            side="left", padx=(8, 2), pady=8
        )
        ttk.Entry(f6app, textvariable=self.signer_name, width=28).pack(
            side="left", padx=4
        )
        ttk.Label(f6app, text="Font size:", width=10).pack(
            side="left", padx=(15, 2)
        )
        ttk.Spinbox(
            f6app, from_=8, to=36, width=5, textvariable=self.font_size
        ).pack(side="left", padx=4)
        ttk.Label(
            f6app, text="(auto-filled from your certificate — edit if needed)"
        ).pack(side="left", padx=10)

        # --- Step 7: Run ---
        f5 = ttk.Frame(self)
        f5.pack(fill="x", **pad)
        ttk.Button(
            f5, text="Sign All PDFs in Folder", command=self._start_bulk_sign
        ).pack(side="left")
        self.progress = ttk.Progressbar(f5, length=300, mode="determinate")
        self.progress.pack(side="left", padx=15)
        ttk.Button(
            f5, text="Preview Signed PDF...", command=self._preview_signed_pdf
        ).pack(side="left", padx=6)

        # --- Log ---
        f6 = ttk.LabelFrame(self, text="Log")
        f6.pack(fill="both", expand=True, **pad)
        self.log_text = tk.Text(f6, height=14, wrap="word")
        self.log_text.pack(fill="both", expand=True, padx=8, pady=8)
        self.log_text.configure(state="disabled")

    # ------------------------------------------------------------- helpers
    def _log(self, msg):
        self.status_queue.put(msg)

    def _poll_queue(self):
        try:
            while True:
                msg = self.status_queue.get_nowait()
                self.log_text.configure(state="normal")
                self.log_text.insert("end", msg + "\n")
                self.log_text.see("end")
                self.log_text.configure(state="disabled")
        except queue.Empty:
            pass
        self.after(200, self._poll_queue)

    def _browse_lib(self):
        path = filedialog.askopenfilename(
            title="Select PKCS#11 driver file (.dll / .so)",
            filetypes=[("Driver files", "*.dll *.so"), ("All files", "*.*")],
        )
        if path:
            self.pkcs11_lib_path.set(path)

    def _browse_source(self):
        path = filedialog.askdirectory(title="Select folder containing PDFs to sign")
        if path:
            self.source_folder.set(path)
            if not self.dest_folder.get():
                self.dest_folder.set(os.path.join(path, "signed"))

    def _browse_dest(self):
        path = filedialog.askdirectory(title="Select folder to save signed PDFs")
        if path:
            self.dest_folder.set(path)

    def _pick_position(self):
        if fitz is None:
            messagebox.showerror(
                "Missing package",
                "Please install PyMuPDF first:\n\npip install pymupdf",
            )
            return

        src = self.source_folder.get().strip()
        if not src or not os.path.isdir(src):
            messagebox.showerror(
                "Select source folder first",
                "Pick your source folder of PDFs in Step 4 before choosing a "
                "signature position.",
            )
            return

        pdf_files = sorted(glob.glob(os.path.join(src, "*.pdf")))
        if not pdf_files:
            messagebox.showinfo("No PDFs found", "No .pdf files found in the source folder.")
            return

        first_pdf = pdf_files[0]
        self._log(f"Opening '{os.path.basename(first_pdf)}' to pick signature position...")
        picker = PositionPicker(self, first_pdf, initial_page=self.sig_page)
        self.wait_window(picker)

        if picker.result_box is not None:
            self.sig_page = picker.result_page
            self.sig_box = picker.result_box
            self.sig_position_label.set(
                f"Page {self.sig_page + 1}, box {self.sig_box} (points) — "
                f"will be used for all PDFs"
            )
            self._log(
                f"Signature position set: page {self.sig_page + 1}, box {self.sig_box}. "
                f"This exact position will be applied to every PDF in the batch."
            )
        else:
            self._log("Signature position selection cancelled.")

    def _show_preview(self, pdf_path, page_index=0):
        if fitz is None:
            messagebox.showerror(
                "Missing package",
                "Please install PyMuPDF first:\n\npip install pymupdf",
            )
            return
        try:
            PdfPreviewWindow(self, pdf_path, initial_page=page_index)
        except Exception as e:
            self._log(f"Could not open preview for {os.path.basename(pdf_path)}: {e}")

    def _preview_signed_pdf(self):
        dst = self.dest_folder.get().strip()
        path = filedialog.askopenfilename(
            title="Select a signed PDF to preview",
            initialdir=dst if dst and os.path.isdir(dst) else None,
            filetypes=[("PDF files", "*.pdf"), ("All files", "*.*")],
        )
        if path:
            self._show_preview(path, self.sig_page or 0)

    # -------------------------------------------------------- token logic
    def _connect(self):
        if pkcs11 is None or signers is None:
            messagebox.showerror(
                "Missing packages",
                "Please install required packages first:\n\n"
                "pip install pyhanko python-pkcs11",
            )
            return

        lib_path = self.pkcs11_lib_path.get().strip()
        if not lib_path or not os.path.isfile(lib_path):
            messagebox.showerror(
                "Driver not found",
                "Please browse to your token's PKCS#11 driver file "
                "(e.g. eps2003csp11.dll) in Step 1.",
            )
            return

        pin = self.pin.get().strip()
        if not pin:
            messagebox.showerror("PIN required", "Please enter your token PIN.")
            return

        self._log(f"Connecting via {lib_path} ...")

        def worker():
            try:
                session = open_pkcs11_session(lib_path, user_pin=pin)
                self.session = session
                certs = list(session.get_objects({pkcs11.Attribute.CLASS: pkcs11.ObjectClass.CERTIFICATE}))
                self.cert_choices = []
                self.all_token_certs = []  # every parsed asn1crypto Certificate on the token
                self.cert_listbox.delete(0, "end")
                if not certs:
                    self._log(
                        "Connected, but no certificates found on the token. "
                        "Check the token in HyperPKI Token Manager."
                    )
                    return

                leaf_count = 0
                ca_count = 0
                for c in certs:
                    try:
                        label = c[pkcs11.Attribute.LABEL]
                    except Exception:
                        label = "(unlabeled certificate)"
                    try:
                        cert_id = c[pkcs11.Attribute.ID]
                    except Exception:
                        cert_id = None
                    try:
                        der_value = bytes(c[pkcs11.Attribute.VALUE])
                    except Exception:
                        der_value = None

                    parsed = None
                    if der_value:
                        try:
                            parsed = asn1_x509.Certificate.load(der_value)
                            self.all_token_certs.append(parsed)
                        except Exception:
                            parsed = None

                    display = label or "(unlabeled)"
                    if cert_id:
                        display += f"  [id: {cert_id.hex()}]"

                    # Only offer end-entity (personal) certificates as signing
                    # choices. CA/root certificates on the token are used
                    # automatically as chain material, never as a signer.
                    is_ca_or_root = False
                    if parsed is not None:
                        try:
                            is_ca_or_root = bool(parsed.ca) or parsed.self_signed in (
                                "yes",
                                "maybe",
                            )
                        except Exception:
                            is_ca_or_root = False

                    if is_ca_or_root:
                        ca_count += 1
                        continue

                    leaf_count += 1
                    self.cert_choices.append((display, cert_id, der_value))
                    self.cert_listbox.insert("end", display)

                if leaf_count == 0:
                    self._log(
                        "Connected, but no personal (non-CA) certificate found on "
                        "the token to sign with."
                    )
                    return

                self.cert_listbox.selection_set(0)
                self._log(
                    f"Connected. Found {leaf_count} signing certificate(s) and "
                    f"{ca_count} CA/root certificate(s) on the token."
                )
                self._autofill_signer_name(0)
            except Exception as e:
                self._log(f"ERROR connecting to token: {e}")
                self._log(traceback.format_exc())

        threading.Thread(target=worker, daemon=True).start()

    def _extract_common_name(self, der_value):
        if not der_value:
            return None
        try:
            cert = asn1_x509.Certificate.load(bytes(der_value))
            cn = cert.subject.native.get("common_name")
            return cn
        except Exception:
            return None

    def _autofill_signer_name(self, idx):
        if idx < 0 or idx >= len(self.cert_choices):
            return
        _, _, der_value = self.cert_choices[idx]
        cn = self._extract_common_name(der_value)
        if cn:
            self.signer_name.set(cn)

    def _on_cert_select(self, event=None):
        sel = self.cert_listbox.curselection()
        if sel:
            self._autofill_signer_name(sel[0])

    # ------------------------------------------------ certificate chain
    def _build_chain(self, leaf_der):
        """
        Given the leaf (signing) certificate's DER bytes, walk up the issuer
        chain (intermediate CA(s) -> root CA) so the full chain can be
        embedded in the signature. Without this, PDF readers can only show
        the signature as valid if the viewer's machine has separately/
        manually trusted that one certificate — other people opening the
        file will see an unverified signature. Embedding the chain lets
        readers validate automatically against the standard trusted root
        list (this works as long as the issuing CA is itself in that trust
        list, which licensed Indian DSC-issuing CAs generally are).
        """
        chain = []
        try:
            current = asn1_x509.Certificate.load(leaf_der)
        except Exception as e:
            self._log(f"Could not parse leaf certificate for chain building: {e}")
            return chain

        seen = set()
        for _ in range(6):  # safety cap on chain depth
            if current.self_signed in ("yes", "maybe"):
                break
            issuer_cert = self._find_issuer_on_token(current, seen)
            if issuer_cert is None:
                issuer_cert = self._fetch_issuer_via_aia(current)
            if issuer_cert is None:
                self._log(
                    "Could not locate the full issuer chain automatically. "
                    "Signatures will still work but may need the issuing "
                    "CA's certificate to be trusted manually on the "
                    "recipient's machine."
                )
                break
            chain.append(issuer_cert)
            key = (issuer_cert.subject.native.get("common_name"), issuer_cert.serial_number)
            seen.add(key)
            current = issuer_cert

        if chain:
            names = " -> ".join(
                c.subject.native.get("common_name", "unknown") for c in chain
            )
            self._log(f"Certificate chain resolved: {names}")
        return chain

    def _find_issuer_on_token(self, cert, seen):
        for cand in self.all_token_certs:
            try:
                if cand.subject == cert.issuer:
                    key = (cand.subject.native.get("common_name"), cand.serial_number)
                    if key not in seen:
                        return cand
            except Exception:
                continue
        return None

    def _fetch_issuer_via_aia(self, cert):
        try:
            aia = cert.authority_information_access_value
        except Exception:
            aia = None
        if not aia:
            return None

        url = None
        for desc in aia:
            try:
                if desc["access_method"].native == "ca_issuers":
                    loc = desc["access_location"]
                    if loc.name == "uniform_resource_identifier":
                        url = loc.native
                        break
            except Exception:
                continue
        if not url:
            return None

        try:
            import urllib.request

            self._log(f"Downloading issuer certificate from {url} ...")
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=15) as resp:
                data = resp.read()
        except Exception as e:
            self._log(f"Could not download issuer certificate from {url}: {e}")
            return None

        return self._parse_cert_bytes(data)

    def _parse_cert_bytes(self, data):
        # Try PEM first
        try:
            text = data.decode("ascii", errors="ignore")
            if "-----BEGIN CERTIFICATE-----" in text:
                import base64
                import re

                m = re.search(
                    r"-----BEGIN CERTIFICATE-----(.*?)-----END CERTIFICATE-----",
                    text,
                    re.S,
                )
                if m:
                    der = base64.b64decode(m.group(1).strip())
                    return asn1_x509.Certificate.load(der)
        except Exception:
            pass

        # Try raw DER X.509
        try:
            return asn1_x509.Certificate.load(data)
        except Exception:
            pass

        # Try PKCS#7 (.p7b/.p7c) — some CAs serve issuer certs this way
        try:
            from asn1crypto import cms

            ci = cms.ContentInfo.load(data)
            certs = ci["content"]["certificates"]
            if len(certs) > 0:
                return certs[0].chosen
        except Exception as e:
            self._log(f"Could not parse downloaded issuer certificate: {e}")
        return None

    # ------------------------------------------------------------ signing
    def _build_stamp_style(self):
        """
        Plain text-only appearance: just the name, date, and time — no
        default 'seal' graphic, no border, no background fill, at the
        font size chosen in Step 6.
        """
        size = (self.font_size.get() or 14) + 1  # "one size increase" per user request
        return TextStampStyle(
            border_width=0,
            background=None,
            background_opacity=0,
            text_box_style=TextBoxStyle(
                font=SimpleFontEngineFactory('Helvetica-Bold', 0.6),
                font_size=size,
                text_color=(0, 0, 0),
                box_layout_rule=SimpleBoxLayoutRule(
                    x_align=AxisAlignment.ALIGN_MID,
                    y_align=AxisAlignment.ALIGN_MID,
                    margins=Margins(left=2, right=2, top=2, bottom=2),
                    inner_content_scaling=InnerScaling.SHRINK_TO_FIT,
                ),
            ),
            stamp_text="Digitally signed by\n%(name)s\n%(ts)s",
            timestamp_format="Date: %d-%m-%Y\n%H:%M:%S",
        )

    def _start_bulk_sign(self):
        if self.session is None:
            messagebox.showerror(
                "Not connected", "Connect to your token and load certificates first."
            )
            return
        if not self.cert_choices or self.cert_listbox.curselection() == ():
            messagebox.showerror(
                "No certificate selected", "Select a certificate from the list."
            )
            return
        if self.sig_box is None:
            messagebox.showerror(
                "Signature position not set",
                "Click 'Pick Signature Position...' in Step 5 first, so the "
                "same spot can be used on every PDF.",
            )
            return

        src = self.source_folder.get().strip()
        dst = self.dest_folder.get().strip()
        if not src or not os.path.isdir(src):
            messagebox.showerror("Source folder missing", "Pick a valid source folder.")
            return
        if not dst:
            messagebox.showerror("Destination folder missing", "Pick a destination folder.")
            return
        os.makedirs(dst, exist_ok=True)

        idx = self.cert_listbox.curselection()[0]
        display, cert_id, der_value = self.cert_choices[idx]

        pdf_files = sorted(glob.glob(os.path.join(src, "*.pdf")))
        if not pdf_files:
            messagebox.showinfo("No PDFs found", "No .pdf files found in the source folder.")
            return

        signer_name = self.signer_name.get().strip() or self._extract_common_name(der_value) or "Signed"
        stamp_style = self._build_stamp_style()

        self.progress["maximum"] = len(pdf_files)
        self.progress["value"] = 0

        threading.Thread(
            target=self._sign_all,
            args=(
                pdf_files,
                dst,
                display,
                cert_id,
                der_value,
                self.sig_page,
                self.sig_box,
                signer_name,
                stamp_style,
            ),
            daemon=True,
        ).start()

    def _sign_all(
        self,
        pdf_files,
        dst,
        display,
        cert_id,
        der_value,
        sig_page,
        sig_box,
        signer_name,
        stamp_style,
    ):
        self._log(f"Starting bulk sign of {len(pdf_files)} file(s) using '{display}'...")
        self._log(f"Signature will be placed on page {sig_page + 1} at box {sig_box} for every file.")
        self._log(f"Appearance: '{signer_name}' + date/time, font size {self.font_size.get()}.")

        try:
            signing_cert = None
            if der_value:
                signing_cert = asn1_x509.Certificate.load(bytes(der_value))

            ca_chain = self._build_chain(bytes(der_value)) if der_value else []

            signer_kwargs = {"pkcs11_session": self.session}
            if signing_cert is not None:
                signer_kwargs["signing_cert"] = signing_cert
            if cert_id:
                signer_kwargs["key_id"] = bytes(cert_id)
                signer_kwargs["cert_id"] = bytes(cert_id)
            if "key_id" not in signer_kwargs and signing_cert is None:
                signer_kwargs["cert_label"] = display
            if ca_chain:
                signer_kwargs["ca_chain"] = ca_chain

            pkcs11_signer = PKCS11Signer(**signer_kwargs)
        except Exception as e:
            self._log(f"ERROR setting up signer: {e}")
            self._log(traceback.format_exc())
            return

        ok_count = 0
        fail_count = 0
        first_signed_path = None
        first_signed_page = page_for_this_file = sig_page

        for i, src_path in enumerate(pdf_files, start=1):
            fname = os.path.basename(src_path)
            dst_path = os.path.join(dst, fname)
            try:
                # Clamp the page index in case this file has fewer pages
                # than the one the position was picked on.
                page_for_this_file = sig_page
                if fitz is not None:
                    try:
                        with fitz.open(src_path) as d:
                            if sig_page > d.page_count - 1:
                                page_for_this_file = d.page_count - 1
                                self._log(
                                    f"[{i}/{len(pdf_files)}] Note: {fname} has fewer "
                                    f"pages than expected — using page "
                                    f"{page_for_this_file + 1} instead."
                                )
                    except Exception:
                        pass

                with open(src_path, "rb") as inf:
                    writer = IncrementalPdfFileWriter(inf)
                    meta = PdfSignatureMetadata(
                        field_name=f"Signature_{i}",
                        reason=self.reason.get() or None,
                        location=self.location.get() or None,
                    )
                    pdf_signer = PdfSigner(
                        meta,
                        pkcs11_signer,
                        stamp_style=stamp_style,
                        new_field_spec=SigFieldSpec(
                            sig_field_name=f"Signature_{i}",
                            on_page=page_for_this_file,
                            box=sig_box,
                        ),
                    )
                    out_bytes = pdf_signer.sign_pdf(
                        writer,
                        appearance_text_params={"name": signer_name},
                    )
                with open(dst_path, "wb") as outf:
                    outf.write(out_bytes.getbuffer())
                ok_count += 1
                self._log(f"[{i}/{len(pdf_files)}] Signed: {fname}")
                if first_signed_path is None:
                    first_signed_path = dst_path
                    first_signed_page = page_for_this_file
            except Exception as e:
                fail_count += 1
                self._log(f"[{i}/{len(pdf_files)}] FAILED: {fname} -> {e}")
            self.progress["value"] = i

        self._log(f"Done. {ok_count} signed, {fail_count} failed.")
        if fail_count:
            self._log(
                "For failed files, copy the exact error text — driver/PDF "
                "quirks (e.g. already-signed PDFs, form fields) can usually "
                "be fixed with a small tweak."
            )

        if first_signed_path is not None:
            self._log(f"Opening preview of {os.path.basename(first_signed_path)}...")
            self.after(0, lambda: self._show_preview(first_signed_path, first_signed_page))


def main():
    if pkcs11 is None or signers is None or fitz is None:
        print(
            "Missing required packages. Run:\n"
            "    pip install pyhanko python-pkcs11 pymupdf\n"
        )
    app = BulkSignerApp()
    app.mainloop()


if __name__ == "__main__":
    main()
