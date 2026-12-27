# Review guide for Paper VII

Start with the clocks on pages 1–2 and Figure 3 before Theorem 1.1 on page 3.
For a concrete test, read the records in (1.2) alongside Proposition 5.1
on page 9. The general construction in §§6–9 does not use this example.

## Mathematical checks

| Question | Where to test it |
|---|---|
| Can the two paths take different numbers of ticks? | [The meeting from 15 and 13](paper/first.tex) and [the clock definitions](verification/Interchange/Statements.lean). Test a duration of zero at first strict descent. Only the original path stops. |
| Can an earlier meeting disappear? | [Lemma 2.1](paper/clocks.tex). Append the same suffix on both clocks. Its odd inputs are charged on both sides. Check the observation hypothesis. |
| Is a replacement with the right numerator affordable? | [Lemmas 2.4 and 2.5](paper/clocks.tex). Check separately the congruence, the weight and the two strict inequalities on the start. |
| Is the interchange really adjacent? | [Lemma 3.1](paper/interchange-step.tex). First minimize length, then the sum of positions of ones. A prefix is still an allowed tail. Imposing the three lookahead bits before this minimization could invalidate that argument. |
| Is an arbitrarily early start excluded unfairly? | [Lemma 4.1](paper/matching.tex). Check the two uses of the allowance, trimming at the last excess odd input and the comparison using negative reference values. No upper bound is imposed on the incoming time. |
| Which three decisions are needed at tick 2,016? | [§5](paper/example.tex). Compare the successful word at ticks 2,015 and 2,016 and the other word at 2,016. Recompute the three shift lists and inspect both closed sets. The visitor of duration 1,009 starts at the first successor of the visitor of duration 1,010. |
| How are all possible entries into the history covered? | [§6.1–2](paper/trials.tex) and [§6.3–4](paper/blocks.tex). Check conditioning after every prefix, the level-zero residue restriction, the two list sizes and the strict upper limit on the end of the second block in Figure 4. |
| Why does a fixed opening work? | [§7](paper/protect.tex). Follow the upper bound on the gap backwards from the last run. Check the treatment of an absent visitor and the independence of the opening estimate from both the opening length and the wait. |
| Does restarting change the claim about every visitor? | [Proposition 8.1 and Corollary 8.2](paper/last.tex). Restart only for the duration and matching estimates. Exclude an opening match and every nonpositive terminal gap on the full incoming path, counting from its own origin. The threshold is always the original start. |
| Can the decision depend on a small lift? | [Lemma 8.3](paper/last.tex). Test the integral visitor formula on two lifts. Check the use of the original odd budget for divisibility and the simultaneous separation of slopes on all candidate words. |
| Is a single pair fixed before the accuracy is specified? | [§9](paper/ending.tex) and [the final assembly](paper/finish.tex). Allow an empty prescribed list. Choose the suffix capacity before the last run, then extract one pair for unbounded waits. Check the actual signs, the runs crossing joins and the entrance at the terminal cut. |

## Lean checks

Use the [verification guide](verification/) for the source map and
replay instructions. Inspect the definitions and types printed by
[Check.lean](verification/Check.lean). Compare its indexed parity record,
finite sums, least contact date and greatest prior date below the start
with the manuscript. The second reading uses the proved results.

When reporting a discrepancy, give the passage, the relevant declaration
and the first failing implication. For numerical evidence, specify which
clock, which start and whether the three lookahead ticks were included.
