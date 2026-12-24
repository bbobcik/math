# Uniform growth of pruned 3x+1 trees

**Boleslav Bobčík** · [Manuscript source](conjecture-c.tex) · [Verification record](REVIEW.md)

The paper proves Applegate and Lagarias's Conjecture C for signed integer roots
prime to three. It concerns counts at exact depth, including repeated labels.
The constant-factor bounds and convergence of positive forward orbits are separate questions.

## Cite the paper

[All versions · 10.5281/zenodo.25601108](https://doi.org/10.5281/zenodo.25601108)

### Published citation for v1.1.1

Bobčík, B. (2026). *Uniform growth of pruned 3x+1 trees* (Version 1.1.1) [Preprint].
Zenodo. [https://doi.org/10.5281/zenodo.25610570](https://doi.org/10.5281/zenodo.25610570)

## Build the reader copy

Run `python3 build.py` in this directory with Tectonic on the executable path.
The first build may download TeX packages. The output is `build/conjecture-c-v1.1.1.pdf`.
All drawings, citations and definitions are in the TeX sources. To build the paper
separately, copy all TeX source files and [build.py](build.py) together.
The generated files in `build/` are ignored by Git.

Run `python3 build.py all` to build the preprint and both companions.
Each PDF goes into its document's `build/` directory. The shared
[release version](version.tex) supplies the filenames, PDF titles and
subjects, and printed version labels.

For the additional checks, first [verify the Lean project](../verification/).
With PyMuPDF installed for the same Python interpreter, run `python3 -B check.py`.
This rebuilds the PDF, checks the examples against the map, inspects internal links
and printed index pages, and asks Lean to resolve the recorded declarations.
Use `python3 -B check.py --all` to include both companions and check the
metadata and printed version against the versioned filenames.
The review used Python 3.14.4, Tectonic 0.17.0 and PyMuPDF 2.3.

## Reading order

| Sections | Argument | Related Lean sources |
|---|---|---|
| [1](introduction.tex), [2–3](trees.tex) | Exact depth, leaf weights and reduction to U and L | [TreeStatement](../../formal/Collatz/TreeStatement.lean), [Growth](../../formal/Collatz/Growth.lean), [Direct](../../formal/Collatz/Direct.lean) |
| [4–5](entropy.tex) | Entropy of gap lists after observing the root | [Residual](../../formal/Collatz/Residual.lean), [ExtremeEntropy](../../formal/Collatz/ExtremeEntropy.lean) |
| [6](upper.tex) | Proof of U by sampling finite families | [FiniteTransfer](../../formal/Collatz/FiniteTransfer.lean), [StationaryPressure](../../formal/Collatz/StationaryPressure.lean) |
| [7–8](lower.tex) | Proof of L by counting blocks and controlling exceptional visits | [QuarterSmoothing](../../formal/Collatz/QuarterSmoothing.lean), [UniformRule](../../formal/Collatz/UniformRule.lean), [FlexibleMenus](../../formal/Collatz/FlexibleMenus.lean) |
| [9](formal.tex) | Formal statement and verification scope | [TreeExtremes](../../formal/Collatz/TreeExtremes.lean), [public checks](../verification/Check.lean) |
| [10](conclusion.tex) | Full inverse trees, the stronger Conjecture C′ and directions for quantitative bounds | The comparison with unpruned trees is proved in §10.1 of the paper only. |
| [A](compact.tex), [B](windows.tex), [C](digits.tex), [D](selection.tex) | Supporting proofs for §§4–8 | [BlockRates](../../formal/Collatz/BlockRates.lean), [SlidingActivity](../../formal/Collatz/SlidingActivity.lean), [SignalDecay](../../formal/Collatz/SignalDecay.lean), [MenuTest](../../formal/Collatz/MenuTest.lean) |

For the lower bound one can proceed directly from §5 to §7.
The two applications share Theorem 5.1.

## Maintaining the terminology and notation index

Place a single-line marker where the definition begins.

```tex
\entry{key}{Preferred term}{symbol}{meaning}{prerequisite keys}{Lean names}
```

An empty symbol suppresses the notation row. Keep mathematical notation in the
symbol field without delimiters. The final fields take space-separated names.
Lean names are resolved with `open Collatz`. When a construction has several
formal components, the entry points to a related declaration and the table above
identifies the larger argument.

The marker supplies the link target. The build records source locations, domain
or meaning, dependencies, aliases and formal names in `build/register.tsv`.
It also records phrase matches and notation witnesses in `build/occurrences.tsv`.
Update the alias table and the TeX spellings in [build.py](build.py) as needed.
Check both reading orders, the abstract, headings, tables, figure labels and
appendix jumps in the actual reader copy. A matching string cannot tell whether
two occurrences have the same mathematical meaning.
