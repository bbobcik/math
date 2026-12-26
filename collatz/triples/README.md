# Binary triples on Collatz excursions

This is the Lean supplement to [Paper V](../binary-triples/).
Import [Triples](Triples.lean) and open `Collatz.Triples`. The library
concerns forward odd paths. It has no dependency on the inverse-tree
theorems of Papers I–IV.

## Proof map

| Location in the paper | Where to start | What to check |
|---|---|---|
| §1 | [Observation](Triples/Observation.lean), [Minimum](Triples/Minimum.lean) | The endpoint constrains the path but contributes no bits. The minimizing path may depend on both arguments. |
| Theorem 1.1 | [Lower](Triples/Lower.lean), [Narrow](Triples/Narrow.lean#L38) | The uniform lower bound needs only the endpoint comparison. The switch supplies a matching upper bound in the narrow range. |
| Theorem 1.2 | [Results](Triples/Results.lean#L22), [Limits](Triples/Limits.lean) | One onset works at every larger width. The size of an optimal start is unrestricted. |
| Corollary 1.3 | [Threshold](Triples/Threshold.lean), [Results](Triples/Results.lean#L70) | Eventual existence and the limit of the logarithmic ratio are separate conclusions. |
| §§2–3 | [Templates](Triples/Templates.lean), [Switch](Triples/Switch.lean#L91), [ExactUpper](Triples/ExactUpper.lean#L96) | The lifts start at 3 modulo 12. Both upper bounds hold at every width. Width 24 suffices for exact template charges. |
| §4 | [Precision](Triples/Precision.lean#L61), [Bands](Triples/Bands.lean), [Lower](Triples/Lower.lean) | Repeated signed labels close an exact return in one block. The test parameters are chosen before the path. |
| §5 | [IntegerSums](Triples/IntegerSums.lean#L71), [AgeBound](Triples/AgeBound.lean), [Interior](Triples/Interior.lean#L77) | A bound uniform in the number of summands controls the ages of runs. Both ends of the interval matter. |
| §6 | [Witness](Triples/Witness.lean), [Multiplicity](Triples/Multiplicity.lean), [Window](Triples/Window.lean#L76) | Count the possible assignments to one measured triple. |
| §7 | [Wide](Triples/Wide.lean#L79), [EndpointMean](Triples/EndpointMean.lean#L47) | First choose a uniform period bound. Then shrink the permitted exceptional fraction. |
| §8 | [Lock](Triples/Lock.lean#L60), [History](Triples/History.lean#L65), [LargeOrigin](Triples/LargeOrigin.lean#L83) | Cutting at the last exception requires the strict prefix hypothesis. |
| §8.4 | [Endpoint](Triples/Endpoint.lean#L90) | The counterexample gives a strict endpoint rise. |
| Appendix A | [SmallCheck](Triples/SmallCheck.lean), [GridCheck](Triples/GridCheck.lean), [Narrow](Triples/Narrow.lean#L26) | The graph checks include every phase and bin. |
| Appendix B | [OriginCheck](Triples/OriginCheck.lean), [LargeOrigin](Triples/LargeOrigin.lean#L28) | Both marked and unmarked starts are checked. |

## Dependency and verification

The [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json)
pin Ralf Stephan's [Subspace Theorems](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc)
and its mathlib revision. [Corollary 2](https://github.com/rwst/Subspace-Theorems/blob/e345643c2531c6902c38d316c3490f5b55b182cc/Evertse1984/Corollaries.lean#L64-L74)
allows proper subsums to vanish. The proof uses the minimum of the
local factors at three. See [the integer specialization](Triples/IntegerSums.lean)
and the [consumer and axiom checks](Check.lean).

Run the [verification commands](../binary-triples/verification/).
The generated modules belong to the source distribution. The build
requires no private data and does not run the generators.

[MIT for original Lean sources](../../LICENSE.md) ·
[Upstream Apache 2.0 license](LICENSE-SubspaceTheorems)
