# Review guide for Paper VI

Start with the two statements on page 2 of the [paper](paper/triple-hits.tex).
The lower bound concerns every admissible start. For attainment the start
may vary with both the length and the finite width. In the deadline theorem
the comparison is at the specified cut even if there was an earlier dip.

## Mathematical checks

| Question to test | Passage and calculation |
|---|---|
| Does the proof count repeated visits separately and exclude the endpoint? | [Introduction](paper/introduction.tex) and the pre-step hit test in [Count](../hits/Hits/Count.lean). |
| Can a terminal prescription force the required positive inputs even for enormous widths? | [Lemma 2.1 and the switch](paper/attainment.tex). Check the modulus, exact gaps, freedom modulo three and removal of finitely many coincidences. |
| Can a candidate be lost when a gap is appended? | [Appendix A](paper/prefixes.tex). The test overestimates misses. Every prefix of the suffix selected at a last minimum must survive. Review the exceptional opening with thirteen twos and the short matching ends separately. |
| Does the first departure rule cover a measurement ending inside a loss? | [Lemma 3.2](paper/patterns.tex). Consider departures at $N$ and $N+1$ and the deletion of one unmeasured gap. Compare the upper scores at all cuts, including the first one to reach the loss. |
| Does joining the earlier part inadvertently require growth at every cut? | [Appendix B](paper/joins.tex) and [the join search](../hits/Replay.lean). The discarded part has nonpositive total weight. Unused cost must be permitted. |
| What if the orbit goes below the start? | [§4](paper/recovery.tex). Compare the peaks following the first small visit with the two thresholds. The unpruned iteration includes the 136 coefficient exceptions. Check the disjoint losses and both geometric sums without assuming distinctness. |
| Can an addition of one reverse the sign? | [§5](paper/rounding.tex). Verify the lower bound on $x_0$ from the final match, the logarithm bases and the exception list of [Ellison, p. 12-05](https://www.numdam.org/item/STNB_1970-1971____A10_0.pdf#page=6). At cut $N$ the comparison uses no future gaps. |
| Is the stopped orbit defined at the promised deadline? | [§6](paper/descent.tex) and [the ending search](../hits/Replay.lean). The last phase labels $x_{N-1}$. The eleven determined gaps include the measured one. A fall at one cut need not persist to a later cut. |
| Is each deadline sharp under all the stronger restrictions? | Recompute the insertion and last partial turn in [§6](paper/descent.tex). Test the cut at $N-u$ and the choice of phase when $\rho<\delta$. |
| Can a fixed start work at arbitrarily large widths? | [Corollary 6.1](paper/descent.tex). Verify the eight translated residues after deleting unequal numbers of low bits and check the common reference tail. |
| Where does distinctness enter the width-48 limit? | [Theorem C.1](paper/periods.tex). Check the separation between the all-stretch inequality, the harmonic sum and the 148-gap construction. The coefficient table in the [supplement](verification/) uses the same distinction. |

## Computational checks

Read the [Lean proof map](../hits/) and inspect the hypotheses printed by
[Check.lean](../hits/Check.lean). Compare them with the direct bit and path
definitions in [Statements.lean](verification/Statements.lean). Run the
[finite searches](verification/).
An independent implementation can solve the composite congruence and
recompute the positive-prefix lists forwards, dropping precision at every gap.
For the width calculation compare
best finalized scores only at identical pending suffixes. A difference in the
number of intermediate nodes can reflect the order of refinement. A surviving
candidate or an unexamined branch affects the proof.

For any discrepancy, give the passage or routine, the affected hypothesis and
the smallest example or reduction that exhibits it. Separate a failed example
from a failure of a universal exclusion.
