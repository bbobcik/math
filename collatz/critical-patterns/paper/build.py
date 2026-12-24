"""Build the three PDFs using the same paper-specific GitHub release version."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MAIN = "critical-patterns"
DOCS = (MAIN, "synopsis", "origins")


def version():
    """Only numeric three-part releases are used in tags and PDF metadata."""
    source = (HERE / "version.tex").read_text(encoding="utf-8").strip()
    match = re.fullmatch(r"\\newcommand\{\\releaseversion\}\{(\d+\.\d+\.\d+)\}", source)
    if not match:
        raise ValueError("Expected a three-part release version in version.tex")
    return match[1]


def build(name, release):
    """Compile beside the source and keep intermediate files out of Git."""
    folder = HERE if name == MAIN else HERE.parent / name
    out = folder / "build"
    out.mkdir(exist_ok=True)
    subprocess.run(["tectonic", "--keep-logs", "--keep-intermediates",
                    "--outdir", "build", name + ".tex"], cwd=folder, check=True)
    log = (out / (name + ".log")).read_text(encoding="utf-8")
    problems = [line for line in log.splitlines() if re.search(
        r"undefined|multiply defined|Missing character|Overfull|Token not allowed|Rerun to get", line)]
    if problems:
        raise ValueError("\n".join(problems))
    stem = MAIN if name == MAIN else f"{MAIN}-{name}"
    target = out / f"{stem}-v{release}.pdf"
    (out / (name + ".pdf")).replace(target)
    print(target)
    return target


def prepare(files, release):
    """Keep each unsigned candidate separate from previous versions."""
    folder = HERE / "build" / f"{MAIN}-v{release}"
    expected = {pdf.name for pdf in files} | {"SHA256SUMS"}
    folder.mkdir(exist_ok=True)
    if any(item.name not in expected or item.is_symlink() for item in folder.iterdir()):
        raise SystemExit(f"Unexpected files or signatures in {folder}. Use a fresh build directory.")
    manifest = folder / "SHA256SUMS"
    manifest.unlink(missing_ok=True)
    entries = []
    for pdf in files:
        data = pdf.read_bytes()
        (folder / pdf.name).write_bytes(data)
        entries.append(f"{sha256(data).hexdigest()}  {pdf.name}\n")
    manifest.write_text("".join(entries), encoding="ascii")
    print(manifest)


if __name__ == "__main__":
    args = sys.argv[1:] or [MAIN]
    if len(args) != 1 or args[0] not in (*DOCS, "all", "prepare"):
        raise SystemExit("Usage: python3 build.py [critical-patterns|synopsis|origins|all|prepare]")
    release = version()
    docs = DOCS if args[0] in ("all", "prepare") else args
    files = [build(doc, release) for doc in docs]
    if args == ["prepare"]:
        prepare(files, release)
