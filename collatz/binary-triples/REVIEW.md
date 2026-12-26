# Review guide for The threshold exponent for overlapping binary 111s on Collatz excursions

Please try to falsify the statements on page 2 before reviewing the
presentation. For each issue give a precise location, the hypothesis
at risk and, where possible, a counterexample or a repair. Separate
problems in the written argument from mismatches with the formal
statement. The [paper](paper/binary-triples.tex) is intended to be
read without Lean.

## Claims and dependencies

The optimization concerns overlapping words in the odd **inputs**.
A start may depend on length and width. A return below the initial
value violates the excursion hypothesis even if the endpoint is higher.
The two limits survive the endpoint relaxation. The exact table fails
there for arbitrarily large lengths. No onset or critical-scale
constant is claimed.

* For Theorem 1.1 compare the switch in [§3](paper/lifts.tex)
  with the lower bound in [§4](paper/returns.tex) and [Appendix A](paper/graphs.tex).
  This part does not need the arithmetic estimate.
* For Theorem 1.2 follow the [interior estimate](paper/strips.tex),
  [transfer](paper/witnesses.tex), [cycle selection](paper/selection.tex)
  and [last exception](paper/correction.tex). Check the open-path use
  of Appendix A and the two tests in [Appendix B](paper/origins.tex).
* For Corollary 1.3 check existence before taking logarithms. A strictly
  intermediate target is essential. The proof uses a different minimizing
  path at each width if necessary.

## Where to challenge the argument

1. **Precision and closing a return.** Can a large gap exhaust the
   available precision before a label repeats? Check the order in
   which the bands, block lengths, return precisions and observation
   width are chosen. Check the first-occurrence induction in §4.4 even for
   interlaced pairs of equal labels.
2. **The boundaries of the measured interval.** Check the two
   boundary bits in the signed difference of old runs, the uniformity
   in dimension after grouping short runs and the uncharged highest
   run. Check the choice of constants in the age sum before passing
   to the two cases of the interior estimate.
3. **Counting actual triples.** Check the no-borrow condition, the
   backward error after division by three, the loss of the first
   25 rows and the multiplicity bound. The mark is in a multiple
   of the state. The triple must be in the state itself.
4. **Uniform selection.** Look for a dependence of the period bound
   on the desired exceptional fraction. Check that the argument for
   the final input applies again to a shortened excursion with the
   original width.
5. **The exact correction.** Test the first failed division by three
   in a backward history, the precision needed for its detection,
   the first small destination from a large source, and the distinction
   between entering a cycle and reaching one specified phase. Try the
   four zero-cost rows first under both endpoint conventions.
6. **Formal coverage.** Compare [the consumer statements](verification/Check.lean)
   and [the proof map](../triples/) with the mathematical definitions,
   including the rounding of exponents and the terminal input. Check
   that no finite test or arithmetic bound is left as a hypothesis of
   a main result. The [verification guide](verification/) separates
   the generated data, external replay and Lean certificates.

## Closest comparisons checked through 26 December 2026

[Local digit universality, v2](https://rstation.ai/problems/collatz/papers/433/v2)
includes fixed-word conclusions on non-eventually-periodic orbits.
Check whether any immediate quantitative consequence also controls a
minimum over changing starts on finite excursions.
[Run counts, v3](https://rstation.ai/problems/collatz/papers/284/v3)
and [distance-three disagreements](https://rstation.ai/problems/collatz/papers/292/v1)
are especially relevant to rational patterns and finite bounds.

[Liu](https://aixiv.online/abs/2612.03224) and the earlier
[Erdős 1146 research](https://github.com/1337isnot1337/solved-conjectures/tree/c9f447dff4917b018e1f9896022dec2c262e1362/results/erdos-1146-expansion)
must be credited for the digit-change results. In particular check
[equation (3)](https://github.com/1337isnot1337/solved-conjectures/blob/c9f447dff4917b018e1f9896022dec2c262e1362/results/erdos-1146-expansion/reciprocals.md).
The question here is whether the argument for an interior interval
with arbitrary surrounding digits, and its application to the affine
odd map, are adequately distinguished from those estimates.

For the arithmetic step compare [Bugeaud–Evertse, Proposition 2.1](https://arxiv.org/pdf/1611.00485v1#page=5)
with [Evertse, Corollary 2](https://www.numdam.org/item/CM_1984__53_2_225_0/)
and [Stephan's formal proof](https://github.com/rwst/Subspace-Theorems/blob/e345643c2531c6902c38d316c3490f5b55b182cc/Evertse1984/Corollaries.lean#L64-L74).
Check the use of the minimum when proper subsums vanish.

Finally compare the [synopsis](synopsis/synopsis.tex) and
[research story](origins/origins.tex) against the scope of the
theorems. Local file and line references in §9 await a public source
revision before they can become immutable links.
