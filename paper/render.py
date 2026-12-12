"""Compile the Chinese and English papers using the current LaTeX sources."""
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
out = root / "output" / "pdf"
out.mkdir(parents=True, exist_ok=True)
for suffix in ("", "-EN"):
    subprocess.run(
        ["tectonic", "--outdir", str(out), f"paper/Zoo-Rules-Lean4{suffix}.tex"],
        cwd=root, check=True,
    )
