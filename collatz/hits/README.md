# Lean proofs for odd inputs containing a binary triple

The definitions and proofs for [the paper](../triple-hits/) are in
`Collatz.Hits`. The package targets Lean 4.37.1 to use the
[formalization of Matveev’s theorem](https://github.com/jcobosmeta/lean-matveev-theorem/tree/47f36108d49316f6ce40dfba30c5f4eb4fed4c4b).
It reads the original observation and aligned diagram modules from
[Paper V](../triples/) and compiles them in its own build directory.
[Base](Hits/Base.lean) extracts the finite lifting and digit lemmas,
the slope and its bounds from that paper. Keep both directories at
their current relative locations.

## Proof map

| Claim | Lean source | Scope |
|---|---|---|
| Input count | [Count](Hits/Count.lean), [Rows](Hits/Rows.lean) | `bit`, `miss_iff`, `zero_iff` and `mono` connect the mask to Paper V's copies and prove monotonicity in width. `Path` permits dips and repeated inputs. |
| Theorem 1.1, attainment | [Bits](Hits/Bits.lean), [Lifts](Hits/Lifts.lean), [Attainment](Hits/Attainment.lean) | `attainment` gives the stated count on strict excursions above any requested starting bound, with initial residue 3 modulo 12. It holds for every positive length and every width at least three. |
| Theorem 1.1, cutoffs | [Witness](Hits/Witness.lean), [Cutoffs](Hits/Cutoffs.lean) | `length_cutoff` and `width_cutoff` give actual stopped paths. The kernel evaluates both witnesses and verifies the floor comparisons by integer powers. |
| Theorem 1.2, construction | [Clock](Hits/Clock.lean), [Fall](Hits/Fall.lean), [Rows](Hits/Rows.lean), [Turns](Hits/Turns.lean), [Sharp](Hits/Sharp.lean) | `records` excludes all boundary ties. `sharp` supplies `Realizes` for every length at least 500 and every width at least 11. The exact count, clock, strict comparisons, survival, distinctness and residue are checked together. |
| Appendix B | [Powers](Hits/Powers.lean) | `short_budget` proves both ranges of the input-size test. The 663 power comparisons are evaluated by the kernel. |
| Appendix A and Corollary 6.1 | [Units](Hits/Units.lean) | `inverse_units` and `translated` check the two finite modular calculations. |
| Lemma 5.1 | [Separation](Hits/Separation.lean) | `sign` proves both strict signs from the size assumptions. `long_squeeze` and `deadline_from_table` apply the result to the count and the common cut. |
| Universal implications | [Comparison](Hits/Comparison.lean) | `weight_test`, `squeeze` and `deadline_of_estimates` prove implications under the hypotheses in their types. |
| Ending and descent | [Ending](Hits/Ending.lean), [Futures](Hits/Futures.lean), [Phases](Hits/Phases.lean) | `Run.future` deduces the bounds at the four cuts from the phase and score conditions. |
| Positive prefixes | [Words](Hits/Words.lean), [Alignment](Hits/Alignment.lean), [Scan](Hits/Scan.lean), [Freeze](Hits/Freeze.lean), [ScoreBound](Hits/ScoreBound.lean) | `Word.bound` relates the backwards list to every positive prefix. `four` and `cut` apply the search at a last minimum. |
| Departures | [ExitTest](Hits/ExitTest.lean), [ExitCheck](Hits/ExitCheck.lean), [Departure](Hits/Departure.lean) | `departure` bounds all the intermediate cuts, including the first to lose six. It needs only the last thirty prescribed gaps. |
| Weight and joins | [JoinTest](Hits/JoinTest.lean), [Attach](Hits/Attach.lean), [Join](Hits/Join.lean), [Weight](Hits/Weight.lean) | `free_bound` and `join_bound` use the same tree. The latter allows unused divisions and earlier dips. |
| Correction | [Correction](Hits/Correction.lean), [Geometric](Hits/Geometric.lean), [Intervals](Hits/Intervals.lean), [High](Hits/High.lean), [Estimates](Hits/Estimates.lean) | `high_err` bounds the additions before a small visit. `nonnegative` derives the final score bound from the endpoint and the count. `estimates` combines all four local inequalities with that conclusion. |
| Small visits | [Peak](Hits/Peak.lean), [Visit](Hits/Visit.lean), [Tail](Hits/Tail.lean), [SmallTail](Hits/SmallTail.lean), [ShortBudget](Hits/ShortBudget.lean) | `visit7` and `visit17` certify both upper bounds on peaks. `short_large` handles every endpoint above 3077 through length 163. |
| Recoveries | [Recovery](Hits/Recovery.lean), [Coverage](Hits/Coverage.lean) | `recovery_bound` checks the forward equations and every qualifying cut. `tail_coverage` and `recovery_coverage` supply the two kernel computations for small visits and small starts. |
| Long paths | [Transport](Hits/Transport.lean), [Size](Hits/Size.lean), [Persistence](Hits/Persistence.lean), [Paths](Hits/Paths.lean) | `long_path` uses the estimates to prove equality of the count and clock, survival and the comparison at the specified cut. |
| Theorems 1.1 and 1.2 | [Minimum](Hits/Minimum.lean), [Conclusions](Hits/Conclusions.lean), [Results](Hits/Results.lean) | `minimum` and `descent` apply [`Joint.checked`](Hits/Joint.lean). Their only numerical hypotheses are the stated lower bounds on length and width. `deadline_table` gives the four open intervals. |

## Checking the statements

Start with [Results](Hits/Results.lean). The finite estimates are
arguments of intermediate lemmas. Each application in the two final
proofs supplies those arguments. In particular, `Joint.checked` proves
`joint [] 89 = true` from the generated branch proofs. The empty list
is the root and the depth includes the test for an empty level 88.
All branches are checked by the kernel, independently of how the
generator chooses the subdivisions.

[Check.lean](Check.lean) prints the exported types and audits the
transitive axioms of every local declaration, including private
declarations. [Statements.lean](../triple-hits/verification/Statements.lean)
counts the set of input indices directly from three adjacent bits and
checks the theorems with the floors and stopped paths written out.
[Replay.lean](Replay.lean) separately reproduces the finite tables.
No theorem uses its output. The fixed-start corollary and the limiting
rates are outside the two main theorem proofs. See the
[verification guide](../triple-hits/verification/) for commands, the
two correction arguments and the correspondence with the tables.

## Separation of powers

The article gives a short proof using Ellison. The Lean proof uses
a second argument. For exponents through $10^{14}$ it bounds the
error of $766512153894657/483615324366283$ as an approximation to
$\log_2 3$ by Taylor expansions of $\log 2$ and $\log(3/2)$.
Above that range it applies [Matveev’s bound](https://doi.org/10.1070/IM2000v064n06ABEH000314)
in the form [two_three](https://github.com/jcobosmeta/lean-matveev-theorem/blob/47f36108d49316f6ce40dfba30c5f4eb4fed4c4b/Matveev/StatementCheck.lean)
proved by Javier Cobos del Álamo and contributors. In both ranges the
strict comparison absorbs the added ones by an integer envelope.
Neither route needs to assume Ellison’s theorem in Lean.
