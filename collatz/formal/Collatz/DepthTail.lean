module

public import Collatz.LevelDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Drop the trits above level l, uniformly in the number of ticks.
The sum of the clocked energies controls the square of the mean
error. The bound also passes to the stationary table by taking
a limit at any two fixed precisions. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Quarter MeasureTheory Real Filter Topology Finset

/-- On each fixed cylinder the tree laws approach the stationary law. -/
theorem mass_convergence (n z : ℕ) :
    Tendsto (fun k => (treeMass k).mass n z) atTop (𝓝 (stationaryMass.mass n z)) := by
  have t := (quotient_limit n z).div_const (unitScale n)
  rw [unscale] at t
  exact t

/-- At fixed precisions the finite error involves only finitely many
cylinder masses. It is therefore continuous in their values. -/
theorem error_convergence {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) :
    Tendsto (fun k => meanError uniformUnits ((treeMass k).level n) ((treeMass k).level l))
      atTop (𝓝 (meanError uniformUnits (stationaryMass.level n) (stationaryMass.level l))) := by
  simp_rw [TernaryMass.level_error _ hl h]
  apply tendsto_finsetSum
  intro z _
  exact ((mass_convergence n z).sub
    (((mass_convergence l (z%3^l)).mul_const (unitScale l)).div_const (unitScale n))).abs

/-- The factor 16 consists of two from triangular discrimination,
two from the signal normalization and four from the final sign. -/
theorem high_trits (k : ℕ) {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) :
    (meanError uniformUnits ((treeMass k).level n) ((treeMass k).level l))^2 ≤
      16 * ∑ i ∈ Ico l n, source.clockNoise i := by
  rw [TernaryMass.level_error _ hl h]
  apply ((treeMass k).flat_error h).trans
  have b := sum_le_sum (s := Ico l n) fun i _ => tree_energy k i
  rw [← mul_sum] at b
  linarith

/-- A common power error for all finite tree densities and the
stationary density. The last clock is unrestricted. -/
theorem level_power_of_decay {a : ℝ} (ha : 0 < a) (d : StationaryWords.Quarter.DigitDecay a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ n ≥ l,
      (∀ k : ℕ, meanError uniformUnits ((treeMass k).level n) ((treeMass k).level l) ≤
        C * (l:ℝ)^(-a)) ∧
      meanError uniformUnits (stationaryMass.level n) (stationaryMass.level l) ≤
        C * (l:ℝ)^(-a) := by
  obtain ⟨C,p,t⟩ := d.tail ha
  refine ⟨√(16*C),by positivity,?_⟩
  filter_upwards [t,eventually_ge_atTop 1] with l hl one n hn
  have b (k) : meanError uniformUnits ((treeMass k).level n) ((treeMass k).level l) ≤
      √(16*C) * (l:ℝ)^(-a) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast
    rw [show -a*2 = -(2*a) by ring,mul_assoc]
    exact (high_trits k one hn).trans (mul_le_mul_of_nonneg_left (hl n) (by norm_num))
  exact ⟨b,le_of_tendsto' (error_convergence one hn) b⟩

/-- Specialization to the unconditional grid estimate. -/
theorem level_power {a : ℝ} (ha : 0 < a) (le : a ≤ 53/10000) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ n ≥ l,
      (∀ k : ℕ, meanError uniformUnits ((treeMass k).level n) ((treeMass k).level l) ≤
        C * (l:ℝ)^(-a)) ∧
      meanError uniformUnits (stationaryMass.level n) (stationaryMass.level l) ≤
        C * (l:ℝ)^(-a) :=
  level_power_of_decay ha (StationaryWords.Quarter.grid_decay.weaken le)

/-- A bound with positive polynomial exponent gives convergence in
the integral metric. This form is useful for passing to cylinder sets. -/
theorem tendsto_mean_of_power {a C : ℝ} (ha : 0 < a)
    {u : ℕ → TernaryUnit → ℝ} {f : TernaryUnit → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, meanError uniformUnits (u n) f ≤ C * (n:ℝ)^(-a)) :
    Tendsto (fun n => meanError uniformUnits (u n) f) atTop (𝓝 0) := by
  have t := ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) h

/-- The probability specified by the quarter-gap cylinders has an
integrable density. Its own trit approximations converge in L¹ at
the stated polynomial rate. -/
theorem quarter_profile_of_decay {a : ℝ} (ha : 0 < a) (d : StationaryWords.Quarter.DigitDecay a) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ (∀ x, 0 ≤ f x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop,
        meanError uniformUnits (stationaryMass.level l) f ≤ C * (l:ℝ)^(-a) := by
  obtain ⟨C,hC,e⟩ := level_power_of_decay ha d
  have t : Tendsto (fun l : ℕ => C * (l:ℝ)^(-a)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul C
  obtain ⟨f,m,ig,p,b⟩ := mean_limit stationaryMass.level stationaryMass.integrable
    stationaryMass.level_nonneg t (e.mono fun _ h n hn => (h n hn).2)
  exact ⟨f,⟨m,ig,Eventually.of_forall p,
    stationaryMass.density_of_limit ig p (tendsto_mean_of_power ha b)⟩,p,C,hC,b⟩

/-- Specialization to the unconditional grid estimate. -/
theorem quarter_profile {a : ℝ} (ha : 0 < a) (le : a ≤ 53/10000) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ (∀ x, 0 ≤ f x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop,
        meanError uniformUnits (stationaryMass.level l) f ≤ C * (l:ℝ)^(-a) :=
  quarter_profile_of_decay ha (StationaryWords.Quarter.grid_decay.weaken le)

end Collatz.InverseTree
