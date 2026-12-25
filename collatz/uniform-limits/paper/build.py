"""Typeset the three reader copies and optionally prepare an unsigned set."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MAIN = "uniform-limits"
DOCS = (MAIN, "synopsis", "origins")


def version():
    """Only numeric three-part releases are used in tags and PDF metadata."""
    source = (HERE / "version.tex").read_text(encoding="utf-8").strip()
    match = re.fullmatch(r"\\newcommand\{\\releaseversion\}\{(\d+\.\d+\.\d+)\}", source)
    if not match:
        raise ValueError("Expected a three-part release version in version.tex")
    return match[1]


def outputs(name, release):
    """Keep local builds separate from the versioned distribution directory."""
    folder = HERE if name == MAIN else HERE.parent / name
    out = folder / "build"
    stem = MAIN if name == MAIN else f"{MAIN}-{name}"
    return out, out / f"{stem}-v{release}.pdf"


def linked(path):
    """Writing through a hard link could also change a signed copy elsewhere."""
    return path.is_symlink() or (path.is_file() and path.stat().st_nlink > 1)


def check_outputs(docs, release, preparing):
    """Refuse the entire request before overwriting a signed or linked file."""
    for name in docs:
        out, _ = outputs(name, release)
        if out.parent.is_symlink() or out.is_symlink() or (out.exists() and not out.is_dir()):
            raise SystemExit(f"Use an ordinary build directory instead of {out}")
        if out.exists():
            for item in out.iterdir():
                if linked(item) or item.suffix.lower() in (".asc", ".sig"):
                    raise SystemExit(f"Signature or link at {item}. Use a fresh build directory.")
    if preparing:
        folder = HERE / "build" / f"{MAIN}-v{release}"
        expected = {outputs(doc, release)[1].name for doc in docs} | {"SHA256SUMS"}
        if folder.exists() and (not folder.is_dir() or any(
                item.name not in expected or linked(item) or not item.is_file()
                for item in folder.iterdir())):
            raise SystemExit(f"Unexpected files or signatures in {folder}. Use a fresh build directory.")


def build(name, release):
    """Compile beside the source and keep intermediate files out of Git."""
    out, target = outputs(name, release)
    out.mkdir(exist_ok=True)
    subprocess.run(["tectonic", "--keep-logs", "--keep-intermediates",
                    "--outdir", "build", name + ".tex"], cwd=out.parent, check=True)
    log = (out / (name + ".log")).read_text(encoding="utf-8")
    problems = [line for line in log.splitlines() if re.search(
        r"undefined|multiply defined|Missing character|Overfull|Token not allowed|Rerun to get", line)]
    if problems:
        raise ValueError("\n".join(problems))
    (out / (name + ".pdf")).replace(target)
    print(target)
    return target


def prepare(files, release):
    """Keep each unsigned candidate separate from previous versions."""
    folder = HERE / "build" / f"{MAIN}-v{release}"
    folder.mkdir(exist_ok=True)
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
        raise SystemExit("Usage: python3 build.py [uniform-limits|synopsis|origins|all|prepare]")
    release = version()
    docs = DOCS if args[0] in ("all", "prepare") else args
    check_outputs(docs, release, args == ["prepare"])
    files = [build(doc, release) for doc in docs]
    if args == ["prepare"]:
        prepare(files, release)
