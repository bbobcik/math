module

public import Collatz.LongWindows
public import Collatz.ConjectureCProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pattern concentration for uniform sampling of pruned inverse leaves. Normalize the
exceptional mass by Conjecture C only at the end. The weighted form
isolates the additional lower bound on total mass. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Filter Real Finset

/-- Only the lower pressure bound is needed to normalize the weights. -/
def WeightedLower (D : Tilt) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 →
    exp ((D.t-ε)*k) ≤ weighted D.w k z

/-- Divide by the total mass and reserve half the exponential gain.
The result holds simultaneously on all long intervals of a sampled path. -/
theorem weighted_patterns_of_lower {D : Tilt} (low : WeightedLower D) :
    WeightedPatterns D.w := by
  intro u _ ε δ he hd
  obtain ⟨d,pos,high⟩ := rare_intervals D u he hd
  refine ⟨d/2,half_pos pos,?_⟩
  filter_upwards [high,low _ (half_pos pos)] with k hi lo z hz
  have large := lo z hz
  apply (div_le_iff₀ ((exp_pos _).trans_le large)).mpr
  apply (hi z hz).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left large (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

/-- The denominator at unit weight is controlled by the verified
uniform growth theorem, including for roots varying with depth. -/
theorem unit_lower : WeightedLower Tilt.unit := by
  intro ε he
  have h := (Growth.rate_iff (fun k (z : Root) => positive k z.val) _).mpr conjectureC
  filter_upwards [h ε he] with k hk z hz
  rw [Tilt.unit_t,show Tilt.unit.w = 1 from rfl,weighted_one]
  exact (hk ⟨z,hz⟩).1

/-- Overlapping parity patterns at depth k concentrate around the
Bernoulli law of parameter one quarter. The exceptional set includes
a path if even one interval of length at least δk has error above ε. -/
theorem parityPatterns : PatternConcentration := by
  intro u hu ε δ he hd
  have h := weighted_patterns_of_lower unit_lower u hu ε δ he hd
  change ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 →
    pathMass 1 (exceptions u Tilt.unit.p ε δ k z) / weighted 1 k z ≤ exp (-c*k) at h
  simpa only [pathMass,Tilt.unit_p,weighted_one,one_pow,sum_const,nsmul_eq_mul,mul_one] using h

end Collatz.InverseTree
