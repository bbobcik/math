"""Build the paper, its two indexes and a source register for review."""

import argparse
import csv
import hashlib
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "build"
MAIN = "conjecture-c"
version_match = re.fullmatch(
    r"\\newcommand\{\\releaseversion\}\{(\d+\.\d+\.\d+)\}",
    (HERE / "version.tex").read_text(encoding="utf-8").strip(),
)
if not version_match:
    raise ValueError("Expected a numeric release version in version.tex")
VERSION = version_match[1]
COMPANIONS = ("synopsis", "origins")
FORMAL = HERE.parents[1] / "formal"
# Keys are stable definition anchors. Alternative spellings point to the same entry.
ALIASES = {
    "Block": "lower", "Carry": "window", "Cylinder": "local",
    "Doubling": "prune", "Eligible root": "prune", "Extension": "exception",
    "Fourier coefficient": "biasdigit", "Geometric distribution": "geometric",
    "Joint entropy": "entropy", "Leaf weight": "weight",
    "Level": "tree", "Markov property": "markov", "One-gap entropy": "ratesh",
    "Residue observation": "prefix", "Shift": "stationary", "Ternary digit": "unit",
    "Chain rule": "information", "Time budget": "legal", "Uniformity in the root": "conjecture", "Word": "prefix",
}


def entry(line):
    """Read six braced fields. Mathematical notation can have nested groups."""
    fields = []
    level = 0
    for pos, char in enumerate(line[len(r"\entry"):]):
        if char == "{":
            if not level:
                start = pos + 1
            level += 1
        if char == "}":
            level -= 1
            if not level:
                fields.append(line[len(r"\entry"):][start:pos])
    if level or len(fields) != 6:
        raise ValueError(line)
    return fields


# Literal witnesses for TeX macros and local notation whose display differs
# from the index. Reused symbols are matched within their own source part.
WITNESSES = {
    "map": r"T(x)", "leaf": r"\leaf{", "extrema": "N^-(k)", "rates": r"g^\pm(k)",
    "weight": r"\wt{", "gap": r"\(g-1\)", "legal": "S_j", "q": r"q=\log",
    "upper": r"\textbf{U.}", "lower": r"\textbf{L.}", "stationary": "G_i",
    "mean": r"u=\E", "ratesh": r"H=\HH", "residual": "R_n", "trit": r"\lim_n\frac{\HH(V_n",
    "split": "Y=2^", "window": r"\low_i", "geometric": r"\gamma",
    "biasdigit": r"\omega", "signals": "d_i", "ratio": r"\beta=4\log",
    "lean": r"A_k(a)", "exception": r"\rho", "state": "X_t", "visit": "J_N", "increments": "H_j",
}


def register():
    main = (HERE / (MAIN + ".tex")).read_text(encoding="utf-8")
    files = re.findall(r"\\input{([^}]+)}", main)
    parts = {name: (HERE / (name + ".tex")).read_text(encoding="utf-8")
             for name in files if name != "build/index"}
    rows = {}
    for part, source in parts.items():
        for number, line in enumerate(source.splitlines(), 1):
            if not line.startswith(r"\entry"):
                continue
            key, *info = entry(line)
            if key in rows or not info[0] or not info[2]:
                raise ValueError(f"{part}:{number} invalid or duplicate entry {key}")
            rows[key] = (part, number, *info)
    for skip in [False, True]:
        known = set()
        for key, (part, number, _, _, _, needs, _) in rows.items():
            if skip and part == "upper":
                continue
            missing = set(needs.split()) - known
            if missing:
                raise ValueError(f"{part}:{number} {key} presupposes {missing}")
            known.add(key)
    if not set(ALIASES.values()) <= rows.keys():
        raise ValueError("unresolved alias")
    with (OUT / "register.tsv").open("w", encoding="utf-8") as f:
        writer = csv.writer(f, delimiter="\t")
        writer.writerow("label file line term symbol meaning requires Lean aliases".split())
        for key, data in rows.items():
            writer.writerow([key, *data, ", ".join(a for a, k in ALIASES.items() if k == key)])
    # Keep an inventory of actual candidate occurrences for review after edits.
    issues = []
    with (OUT / "occurrences.tsv").open("w", encoding="utf-8") as f:
        writer = csv.writer(f, delimiter="\t")
        writer.writerow(["file", "line", "candidate", "target", "status"])
        for part, source in parts.items():
            plain = re.sub(r"^\\entry.*$", "", source, flags=re.M)
            for key, (home, line, name, symbols, *_) in rows.items():
                candidates = [name, *(a for a, k in ALIASES.items() if k == key)]
                for phrase in candidates:
                    pattern = r"(?<!\w)" + r"\s+".join(map(re.escape, phrase.split())) + r"s?\b"
                    for m in re.finditer(pattern, plain, re.I):
                        n = plain.count("\n", 0, m.start()) + 1
                        early = (files.index(part), n) < (files.index(home), line)
                        writer.writerow([part, n, phrase, key, "review" if early else "after"])
                        if early:
                            issues.append((part, n, phrase))
                if symbols and part == home:
                    witness = WITNESSES.get(key, symbols)
                    suffix = r"(?![a-zA-Z])" if re.fullmatch(r"\\[a-zA-Z]+", witness) else ""
                    hits = list(re.finditer(re.escape(witness) + suffix, plain))
                    if not hits:
                        issues.append((part, line, "missing " + witness))
                    for m in hits:
                        n = plain.count("\n", 0, m.start()) + 1
                        if n < line:
                            issues.append((part, n, witness))
                        writer.writerow([part, n, witness, key, "formula"])
    if issues:
        raise ValueError(f"review first uses {issues}")
    return rows


def make_index(rows):
    terms = {info[2]: key for key, info in rows.items()}
    if len(terms) != len(rows) or terms.keys() & ALIASES.keys():
        raise ValueError("duplicate term")
    terms.update(ALIASES)
    lines = [r"\clearpage\thispagestyle{plain}\phantomsection\label{index}",
             r"\addcontentsline{toc}{section}{Index of terminology and notation}",
             r"\section*{Index of terminology and notation}\linespread{1.0}\selectfont",
             r"\medskip\par", r"\begingroup\small\parindent=0pt"]
    ordered = sorted(terms, key=str.casefold)
    for col in [ordered[:(len(terms)+1)//2], ordered[(len(terms)+1)//2:]]:
        lines.append(r"\begin{minipage}[t]{.484\linewidth}\raggedright")
        previous = ""
        for term in col:
            if previous and term[0] != previous:
                lines.append(r"\vspace{.28em}")
            previous = term[0]
            key = terms[term]
            term = term.replace("′", r"\(^{\prime}\)")
            lines.append(r"\hyperref[d:%s]{\textcolor{black}{%s}\hfill\pageref*{d:%s}}\par" % (key, term, key))
        lines.append(r"\end{minipage}\hfill%")
    lines += [r"\par\endgroup\clearpage\section*{Notation}",
              r"\noindent Symbols are listed in order of introduction.",
              r"\medskip\begingroup\normalsize\parindent=0pt"]
    for key, (_, _, name, symbol, meaning, *_) in rows.items():
        if symbol:
            lines.append(r"\par\smallskip\noindent\begin{minipage}{\linewidth}"
                         r"\hyperref[d:%s]{\makebox[.28\linewidth][l]{\(%s\)}"
                         r"\parbox[t]{.64\linewidth}{\color{black}%s}\hfill\pageref*{d:%s}}"
                         r"\end{minipage}" % (key, symbol, meaning, key))
    lines.append(r"\par\endgroup")
    (OUT / "index.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")


def fingerprint(files):
    digest = hashlib.sha256()
    for path in sorted(files):
        digest.update(path.relative_to(HERE if path.parent == HERE else FORMAL.parent).as_posix().encode() + b"\0")
        digest.update(path.read_bytes() + b"\0")
    return digest.hexdigest()


def pdf_path(name):
    directory = HERE if name == MAIN else HERE.parent / name
    stem = MAIN if name == MAIN else f"{MAIN}-{name}"
    return directory / "build" / f"{stem}-v{VERSION}.pdf"


def typeset(name):
    target = pdf_path(name)
    out = target.parent
    out.mkdir(exist_ok=True)
    subprocess.run(["tectonic", "--keep-logs", "--keep-intermediates", "--outdir", "build",
                    name + ".tex"], cwd=out.parent, check=True)
    log = (out / (name + ".log")).read_text(encoding="utf-8")
    errors = [s for s in log.splitlines() if re.search(
        r"undefined|multiply defined|Missing character|Overfull|Token not allowed|Rerun to get", s)]
    if errors:
        raise ValueError("\n".join(errors))
    (out / (name + ".pdf")).replace(target)
    print("Built", target.name)


def main():
    OUT.mkdir(exist_ok=True)
    rows = register()
    make_index(rows)
    typeset(MAIN)
    print("Manuscript", fingerprint([*HERE.glob("*.tex"), HERE / "build.py"]))
    if (FORMAL / "lean-toolchain").is_file():
        print("Formal sources", fingerprint([*(FORMAL / "Collatz").glob("*.lean"),
              *FORMAL.glob("*.lean"), FORMAL / "lean-toolchain", FORMAL / "lakefile.toml",
              FORMAL / "lake-manifest.json", HERE.parent / "verification" / "Check.lean"]))
    print(len(rows), "entries,", len(ALIASES), "additional lookup terms")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("document", nargs="?", choices=(MAIN, *COMPANIONS, "all"), default=MAIN)
    document = parser.parse_args().document
    if document in (MAIN, "all"):
        main()
    for name in COMPANIONS:
        if document in (name, "all"):
            typeset(name)
