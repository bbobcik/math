# Verification record for the preprint

This record identifies the reviewed reader copy by content. Run [the build](README.md)
to compare the two source fingerprints. The manuscript fingerprint covers all
TeX inputs and the index generator. The formal fingerprint covers the library,
toolchain, Lake configuration and manifest, and [Check.lean](../verification/Check.lean).

| Input | SHA-256 from the build |
|---|---|
| Manuscript | `5ba5995262e73bdb7818a0e73b18f0fabf1a4a9c34298d5f297283a7d3aa5eea` |
| Formal sources | `ac2a1b66473a35e476aed971d94db3b90b224dbb8954b669a624e902521e7e1f` |

The subsequent contact and repository update has manuscript fingerprint
`77a607b3f1bc6c6b3252dbf6bf37c0bb53984d59d467770b662b90104e9890ae`.
The formal fingerprint is unchanged. The revised build passed the example,
internal link and index checks. Visual inspection of this update covered the
byline on p. 1 and reference [5] on p. 30. The full review below applies to
the earlier copy.

## Version 1.1.0

The versioned manuscript fingerprint is
`dbb028f2f0eb1038e7148b963112aac39de8f873814d4e42e20aaa85eadd0e6f`.
The formal fingerprint is unchanged. Comparing the extracted text of all
33 pages against the v1.0.0 release, ignoring whitespace, found only the
new version label and separator on page 1. The build and checks covered
the examples, index, links, Lean names and version labels. The preprint
byline and both companion footers were inspected visually.

## Clarifications after v1.1.0

The manuscript fingerprint after the changes to §§1 and 9 is
`852b129f5f2d85b7e9127277be63b4b8676a69f5c20e9013c28b11893b88ff91`.
The formal fingerprint is unchanged from v1.1.0. The Lean build passed.
The 33-page preprint passed the example, link, index and version checks,
and all 26 Lean names resolved. Visual inspection covered the revised
passages on pages 1, 3 and 19.

## Version 1.1.1

After the prior-work update, the manuscript fingerprint is
`57d1729ad330ba963c20db3f51b36aa8ea426bf155aae768f7a83f2c98e5e48d`.
The formal fingerprint matches v1.1.0. The isolated Lean build and statement
checks passed. The preprint has 33 pages, 348 internal links and 26 resolved
Lean names. The synopsis and origins account have seven and five pages.

## Definitions and conventions

The locators below use the authors' manuscripts. [The bibliography](references.tex)
gives the editions and distinguishes the later preprint comparison.

| Source and locator | Paper | Formal comparison |
|---|---|---|
| [On the Distribution of 3x+1 Trees, p. 1, (1)](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=1) | §1 uses $T$ on signed integers with one halving on an odd step | `TreeStatement.T` and the independent step in the public checks |
| [Trees, p. 4, footnote 2](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=4) | §1 unrolls cycles and distinguishes $\mathcal T_k(a)$ from $\mathcal T_k^*(a)$ | `level` is a set of labels at one depth. Its cardinality is `Nstar`. |
| [Density Bounds I, p. 5, (2.3)](https://websites.umich.edu/lagarias/doc/applegateI.pdf#page=5) and [p. 6, (2.6)–(2.8)](https://websites.umich.edu/lagarias/doc/applegateI.pdf#page=6) | §§2.2–2.3 count weight-one edges, $w_j^k(a)$, the sum $N_k^*(a)$ and the mean | `weightCount` uses `gaps` at a representative. `by_weight` proves the sum by `Signed.card` and `depth`. The path bijection is explained in §2.2. |
| [Trees, p. 7, (5)–(7)](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=7) and [Density Bounds I, p. 8, (2.13)](https://websites.umich.edu/lagarias/doc/applegateI.pdf#page=8) | §1.1 uses $N^-(k),N^+(k)$ and $g^-(k),g^+(k)$ | `InverseTree.minimum` and `maximum` became `Nminus` and `Nplus`. The signatures and proof of `conjectureC_limits` are the direct consumers. No other tracked caller needed the old names. |
| [Density Bounds I, p. 9, Conjecture C](https://websites.umich.edu/lagarias/doc/applegateI.pdf#page=9) | Theorem 1.1 and §3.4 give the exponential rate only | `limits` and `moving` on the signed forward sets |
| [Density Bounds I, p. 2, (1.4)–(1.5)](https://websites.umich.edu/lagarias/doc/applegateI.pdf#page=2) and [p. 5](https://websites.umich.edu/lagarias/doc/applegateI.pdf#page=5) | §10.1 deduces the uniform version of Conjecture B for all integer preimages of an eligible root. | The factor-eight comparison and its corollary are proved in the text only. |
| [Density Bounds I, p. 11, Conjecture C′](https://websites.umich.edu/lagarias/doc/applegateI.pdf#page=11) | §§1.2 and 10.2 distinguish bounded ratios from subexponential growth. | Neither the constant nor the proposed polynomial bound is claimed. |

The recursive natural count `leaves` and the signed set `level` have different types.
A gap includes the odd edge. The formal word index counts only the preceding
doublings. The terms used for entropy and random selection describe the arguments
in this paper. They do not designate the authors' random tree models.

## Reading and rendering checks

- The abstract defines the map and counts preimages under $T^k$, explains
  pruning and states the uniform limit. The Introduction gives the problem on p. 1,
  Theorem 1.1 on p. 2 and previous work and the proof outline on p. 3.
  The formal comparison ends on p. 19. Section 10 occupies p. 20.
  The disclosures on pp. 3 and 20 describe the role of OpenAI Codex and
  the author's responsibility under [arXiv's guidance on generative AI](https://info.arxiv.org/help/moderation/index.html).
  The route to the lower bound goes
  from the end of §5 on p. 12 to §7 on p. 14, with the geometric law
  given again in §7.1.
- Appendix checks covered pp. 21–30. In particular A.3 charges the observation
  on a crossing window at most $k\log 3$. B.3 takes the large-window choice
  before the large-word limit. C.3 proves a summable exponent. D.1–D.2
  distinguish a stationary state from the stationary law of the output gaps.
  The bound on expected visits is converted to a count in §8.4.
- The bibliography begins on p. 30. The index on pp. 31–33 has 63 definition
  targets, 20 additional alphabetical lookups and 49 notation rows.
  The build found no unresolved recorded first uses or prerequisite conflicts
  on either route. All 339 internal link annotations resolved. The 132 index
  links matched the expected definition anchors and printed pages.
- Visual inspection covered all 33 pages and the nine numbered figures.
  The two trees, path weights and two-digit word table were independently
  recalculated. Figures 4, 6, 7, 8 and 9 illustrate constructions.
- For §10.1, forward enumeration checked the comparison and four-step
  growth for all 28 eligible roots with $|a|\le20$ through depth eight.
  The proof works at every depth by grouping the terms in sets of four
  starting from the last level and summing the geometric series.
- A build in a separate directory containing only the paper inputs produced
  identical layout-preserving text extraction. All fonts were embedded.

## Formal checks and scope

The [verification script](../verification/verify.sh) passed after rebuilding the
project modules with the pinned dependencies. All 106 project modules replayed.
The seven checked declarations used only `propext`, `Classical.choice` and
`Quot.sound`. The separate census compared all eligible classes through depth
ten and signed forward enumeration through depth seven. At depth ten the
118,098 classes gave extrema 9 and 32. The paper check for the revised manuscript
resolved all 26 declaration names against the built library.

The verification concerns the stated integer theorem. The written proof uses
two-sided processes and conditional expectations where the library uses finite
word laws and finite tests. Kernel replay does not validate the prose, literature
comparisons or the claim that a particular explanation is clear to every reader.
The terminology check combines a reading of this revision with literal phrase,
notation and dependency checks. New terms and changes of meaning require
another reading. No independent peer review is implied.
