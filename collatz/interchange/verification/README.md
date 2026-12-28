# Lean verification for Paper VII

[The public statements](Interchange/Statements.lean) use the shortcut map from
[Collatz.Tick](../../formal/Collatz/Tick.lean) and the chronological input
parities from [Collatz.LeafParity](../../formal/Collatz/LeafParity.lean).
The proof package reads these sources and compiles its own local imports.
Keep the two directories at their current relative locations.

## Results

* [Collatz.Interchange.firstContactInterchange](Interchange/Family.lean)
  proves [interchange](Interchange/Statements.lean), Theorem 1.1. For
  any lower height factor greater than one and any finite list of complete
  returns, every sufficiently long opening admits a family with fixed
  bounds and a fixed pair of endings. The same infinite word supplies the
  prefixes for an unbounded set of waits. Each wait works for **every**
  pair of positive lifts. The threshold on the wait for any prescribed
  accuracy of the normalized entrance heights is uniform in the lifts.
* [Collatz.Interchange.fifteen](Interchange/Fifteen.lean) gives first contact,
  both clocks and first strict descent for the introductory example.
* [Collatz.Interchange.firstContact2016](Interchange/Finite.lean) proves
  [example2016](Interchange/Statements.lean), Proposition 5.1. The initial four ones, ninety
  repetitions and the later 921 ones are fixed. Every pair of positive
  starts realizing the two respective words and lookahead satisfies the
  opposite contact decisions, bounds and alignment clauses.

Both main declarations have their displayed propositions as conclusions
with no hypotheses. The bounded family and the numerical pair share the
elementary word and matching results. The two proofs are independent of
each other's conclusions. See also the [paper's verification table](../paper/status.tex).

## Reading the finite proof

At a cut after t departures the initial value is still the threshold.
Only observations of the original path stop at its first strict descent.
A visitor from a smaller positive start has an arbitrary number of ticks,
including zero, and may spend at most the original number of odd departures.
Three further inputs identify the next entrance without advancing the clock.

| Claim | Files and declarations |
|---|---|
| Observation, time zero and unrestricted durations | [Clock](Interchange/Clock.lean), especially `descent_contact`, `visit.extend`, `no_earlier`, `visit.lastBelow` |
| Arbitrarily large starts and distinct records | [Lifts](Interchange/Lifts.lean), `many_all` and `different` |
| Residue class, integer paths and uniqueness | [Realization](Interchange/Realization.lean), `lift_class`, `signed_realization`, `signed_magnitude`, `run_test` and `unique_word` |
| Complete returns and lookahead | [Scan](Interchange/Scan.lean), `full_iff_scan` and `mark_end`, compare (1.3) to all three-bit windows, including windows straddling the cut |
| Exact parity and endpoint tests | [Affine](Interchange/Affine.lean), `affine_iff`, `shifted_iff` and `run_dvd` |
| Every suffix replacement | [Decoder](Interchange/Decoder.lean), `shifts_iff`, `match_num`, `match_path` |
| The three rows of shifts | [ExampleWords](Interchange/ExampleWords.lean), `Example.rows` |
| Both visitor origins and durations | [Payment](Interchange/Payment.lean), [Lap](Interchange/Lap.lean), [Witness](Interchange/Witness.lean), `Example.witnesses` |
| Strict heights, weights and terminal factors | [Above](Interchange/Above.lean) and [ExampleHeights](Interchange/ExampleHeights.lean), `Example.both` |
| Odd allowance and signed comparison | [Allowance](Interchange/Allowance.lean), [Signed](Interchange/Signed.lean), [Separation](Interchange/Separation.lean), [RunBounds](Interchange/RunBounds.lean) |
| The visitor must be present and match at tick 1,915 | [Matching](Interchange/Matching.lean), `present`, `matching`, and [AtCut](Interchange/AtCut.lean), `at_run` |
| Exclusion at tick 994 | [Pools](Interchange/Pools.lean), [Score](Interchange/Score.lean), [Reference](Interchange/Reference.lean), [NoFront](Interchange/NoFront.lean), `Example.first_entries`, `Example.no_front` |
| Exclusion of nonpositive shifts | [HighShift](Interchange/HighShift.lean), [NoLow](Interchange/NoLow.lean), `Example.no_low` |
| All earlier sites and both decisions | [Decisions](Interchange/Decisions.lean), `Example.positive`, `Example.plus_first` and `Example.minus_none` |
| Every visitor misses the initial run | [FirstRun](Interchange/FirstRun.lean), [Opening](Interchange/Opening.lean), [Miss](Interchange/Miss.lean), `Example.opening_weights`, `Example.match_miss` |

The signed comparison uses negative integers only as reference values.
Its closed sets are checked one successor at a time. This makes the
exclusions valid for arbitrary elapsed times. The maximum length of a
replacement is bounded by the chosen suffix length. The earlier part of
the visitor has no such bound.

## Choosing the ending

* [Obstruction](Interchange/Obstruction.lean) treats every positive shift
  in one comparison. Use a rise of length `2*(c+5)` after the initial zero,
  where c is the number of zeros in the prescribed list.
* [Closing](Interchange/Closing.lean), [RunClose](Interchange/RunClose.lean)
  and [Through](Interchange/Through.lean) construct a suffix admitting an
  arbitrarily large positive shift. The theorem `positive_exit` provides
  a bound on the number of ones needed to close it. The intermediate
  word is arbitrary and can be empty.
* [Exits](Interchange/Exits.lean) proves `sorted_failure` and `must_fall`.
  Every sorted tail within the given bound precludes every positive shift.
  Any tail admitting one gives a strictly decreasing final multiplier.
* [Restart](Interchange/Restart.lean) returns to the full visitor clock
  after applying the estimate to the part beginning at the last smaller
  value. It also checks payment for the constructed shift.
* [Tail](Interchange/Tail.lean) and [Adjacent](Interchange/Adjacent.lean)
  prove that minimizing the length and then the sum of positions of the
  ones selects two adjacent endings.
* [Windows](Interchange/Windows.lean) separates powers of three from powers
  of two in one of two consecutive windows. [Transfer](Interchange/Transfer.lean)
  uses the native price to transfer the same visitor word between lifts.
* [Uniform](Interchange/Uniform.lean) combines the preceding estimates.
  [FixedPair](Interchange/FixedPair.lean) extracts a single pair of endings
  from a finite list on unbounded waits.
* [Selection](Interchange/Selection.lean) proves `exists_exit` without
  hypotheses. Given the history bounds in `Exit.Estimates`, the result
  `Exit.select` chooses a fixed pair with opposite first-contact decisions
  on every positive lift for unbounded waits. The result `Exit.necessary`
  recovers the positive gap of each actual visitor.

## Supplying the estimates and proving the theorem

The order of choices matters. Once the opening is fixed, first bound the
heights during the wait. Choose the suffix capacity using that bound.
Bound the duration from the last smaller value independently of the new
run. Only then choose its length and select the pair of endings.

| Question | Proof |
|---|---|
| How can both paths be followed using just the original bits? | [Trial](Interchange/Trial.lean), `Trial.along`, and [Order](Interchange/Order.lean), `Trial.quiet.choose` and `Trial.order_gap`. |
| Why do the conditional choices exist? | [Law](Interchange/Law.lean) and [Contraction](Interchange/Contraction.lean) give the finite expectation, conditioning and joining rules. [Scale](Interchange/Scale.lean) proves `initial_scale` and [Tests](Interchange/Tests.lean) proves `Tests.upgraded`. |
| Can one history work at every scale? | [Levels](Interchange/Levels.lean) retains the completed tests. [History](Interchange/History.lean) proves `history_exists`. [Growth](Interchange/Growth.lean), `History.after_fixed`, bounds every lift from below. |
| What if a visitor arrives between block boundaries? | [Coverage](Interchange/Coverage.lean) and [Crossing](Interchange/Crossing.lean) treat the two successive tests. [Passage](Interchange/Passage.lean) proves `Pair.passage`. |
| How is an earlier contact excluded? | [Charge](Interchange/Charge.lean), [Endpoint](Interchange/Endpoint.lean) and [Escape](Interchange/Escape.lean) bound the possible gap. [Preparation](Interchange/Preparation.lean) and [Protection](Interchange/Protection.lean) give `Guard.protect`, including every nonpositive shift. |
| Which part of a visitor has bounded length? | [Last](Interchange/Last.lean), `Route.recent`, applies to the part beginning at the last value below the original start. [OpeningExclusion](Interchange/OpeningExclusion.lean), `Route.miss`, treats the entire incoming path. |
| Where are the hypotheses of the selection result proved? | [Frame](Interchange/Frame.lean), `Frame.exists_frame`, and [Design](Interchange/Design.lean), `Design.choose`, `Design.estimates` and `Design.visitor`. |
| Are the actual entrance heights and the runs at joins covered? | [Parse](Interchange/Parse.lean), [Lengths](Interchange/Lengths.lean), [Directions](Interchange/Directions.lean), `compare_marks`, and [Uniformity](Interchange/Uniformity.lean), `Design.precision`. |
| Where is the fixed pair chosen before the tolerance? | [Assembly](Interchange/Assembly.lean), `assemble`, and [Family](Interchange/Family.lean), `Design.meets` and `firstContactInterchange`. |

## Reproduction

Use the [Lean 4.37.1 toolchain](lean-toolchain), the [Lake configuration](lakefile.toml)
and the [pinned packages](lake-manifest.json). Start in this directory.
For a clean check use a fresh copy of the sources here and of
[`../../formal/Collatz/`](../../formal/Collatz/) at the same relative
location. The external dependencies may be cached. Leave out both
projects' previous build products. On a new machine Lake will need access
to the pinned dependencies and their compiled library cache.

```sh
export LEAN_NUM_THREADS=2
lake exe cache get
lake --no-cache build Interchange:elabArts
lake env lean -DautoImplicit=false -DwarningAsError=true -o .lake/build/lib/lean/Check.olean Check.lean
lake env leanchecker -v Collatz Interchange Check
```

[Check.lean](Check.lean) imports the [public library](Interchange.lean)
and prints types, definitions and axiom dependencies. The
two main declarations use only `propext`, `Classical.choice` and `Quot.sound`.
The last command replays the compiled proofs of the paper, its local
Collatz imports and the consumer against the pinned external dependencies.
The isolated replay for v1.0.0 covered 91 modules.

The [GitHub workflow](../../../.github/workflows/interchange.yml) fetches
only the required part of the mathlib cache. It builds the proofs and runs
`Check.lean` on pushes and pull requests that touch the verification
sources, the shared Collatz modules or the workflow. A manual run also
performs the kernel replay.

The consumer defines the iteration again, reads the bits by index and
sums odd indicators from each origin. It expresses first contact as a
least date and computes the odd counts on the two remaining paths from
their aligned values. `Readback.decisions` spells out the numerical
triples and checks all 2,019 bits. `Readback.family_check` translates the
contact and visitor clauses of `goodAt`, including the greatest date
below the original start. These are checks on the meaning of the
statements. They use the library theorems.

[Printed](Interchange/Printed.lean) checks the illustrated paths, the
three-bit numerators and the numerical inequalities by kernel reduction.
The unbounded history follows from proved estimates on finite distributions.
Its construction requires no sampled paths or external computation.
