# From binary digits to Conjecture C

[Download PDF · 5 pages](https://github.com/bbobcik/math/releases/download/conjecture-c-v1.1.1/conjecture-c-origins-v1.1.1.pdf) · [TeX source](origins.tex) · [Paper and companions](../)

An informal account of the research behind the [paper](../paper/).
The [illustrated synopsis](../synopsis/) follows the argument in its final form.

Build in this directory with Python 3 and Tectonic.

~~~sh
python3 ../paper/build.py origins
~~~

The output is `build/conjecture-c-origins-v1.1.1.pdf`. The build reads the shared
[release version](../paper/version.tex).

## Sources for the chronology

The references below give conversation and message numbers in the author's
Binary Collatz archive (revision d9199e4). Times are UTC. They date reports
of the work. The research notes supply the mathematical details.

| Date in December 2026 | Messages | Evidence |
|---|---|---|
| 17 | T01 M1 | Binary segments, carries and separation by zeros |
| 20–21 | T28 M1, M4, M8, M451–458, M465 | Side question about a shared suffix, correction for 0101, later variation of low bits and transfer to typical inverse cost |
| 22 | T32 M15–16 | Follow a fixed integer and prioritize descent or a meeting with a smaller start |
| 23 | T37 M399–409 | Altered states, worst starting root, six extra steps and lower bound on the number of histories |
| 24 | T37 M438–442 | Common continuations, sharp distance bound and the question of multiplicity. The quotation is from M442. |
| 24 | T37 M443–447 | Conjecture C proposed, dependence and variable odd counts checked, fixed-depth proof recorded |
| 24 | T76 M1, M16, M79, M84 | Request for formalization, conditional proof, both limits proved and proof committed |

The table for 0101 uses the first four rows of T28 M8. The meeting at 20,
the example ending at 853 and the two groups of dots illustrate the
arguments. They are editorial examples. The 2,228,224 continuations are
the combined total of two tests, documented in *All 2,228,224 exits still
work after losing capped entry*. The 355 by 8 check is described in the
research note on common cuts.

The 21 December note *Least total cost in a typical inverse tree* credits
[Mahler, Theorem 3 and Table 1](https://rstation.ai/problems/collatz/papers/383).
Its use of [Tao, Proposition 1.14](https://arxiv.org/abs/1909.03562)
belongs to that earlier route. The 23 December note *The worst inverse
cost has the same limit as the typical cost* gives the fair coin rule.
The [paper](../paper/) uses a shorter route with a two-choice rule in §8.
