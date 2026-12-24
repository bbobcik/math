module

public import Collatz.DepthTail
public import Collatz.QuarterRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convergence in mean for ordinary counts. At depth k keep the first ⌊k/32⌋
trits. On these, the one-tick transfer approximates the stationary
table exponentially well. The discarded error on both sides is
small in mean by the clocked trit estimate. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Real Filter Topology

/-- The projections on the probability scale recover the quotient density. -/
theorem tree_level (k n : ℕ) (x : TernaryUnit) :
    (treeMass k).level n x = quotient k n (x.val n) :=
  div_mul_cancel₀ _ (scale_pos _).ne'

/-- The full tree density appears as soon as the last possible trit
is included, with no passage to a later tick. -/
theorem level_exact (k : ℕ) : (treeMass k).level (k+1) = treeProfile k := by
  funext x
  rw [tree_level,quotient_exact le_rfl _ (x.unit _)]
  rfl

/-- The stationary finite density in the same normalization. -/
theorem stationary_level (n : ℕ) (x : TernaryUnit) :
    stationaryMass.level n x = residueDensity n (x.val n) := mul_comm _ _

/-- All depths at least 32l see the same l-trit table with a
pointwise error of at most 4^(−l). -/
theorem low_trits {l k : ℕ} (size : 32*l ≤ k) (x : TernaryUnit) :
    |(treeMass k).level l x - stationaryMass.level l x| ≤ (1/4:ℝ)^l := by
  rw [tree_level,stationary_level]
  refine (quotient_error _ _ _).trans ?_
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num) size
  apply (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 6^l by positivity)).trans
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- Convert the low-trit error to the same power used for the tail. -/
theorem low_mean {a : ℝ} (le : a ≤ 1) {l k : ℕ} (hl : 1 ≤ l) (size : 32*l ≤ k) :
    meanError uniformUnits ((treeMass k).level l) (stationaryMass.level l) ≤ (l:ℝ)^(-a) := by
  have cap : (1/4:ℝ)^l ≤ (l:ℝ)^(-a) := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by exact_mod_cast hl)
      (show (-1:ℝ) ≤ -a by linarith))
    rw [rpow_neg_one,one_div,inv_pow]
    apply inv_anti₀ (by exact_mod_cast (show 0 < l by omega))
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) l)
  have h := integral_mono_of_nonneg (μ := uniformUnits)
    (Eventually.of_forall fun x => abs_nonneg ((treeMass k).level l x - stationaryMass.level l x))
    (integrable_const ((1/4:ℝ)^l)) (Eventually.of_forall (low_trits size))
  simpa only [integral_const,probReal_univ,one_smul,meanError] using h.trans (by
    simpa using cap : (∫ _ : TernaryUnit, (1/4:ℝ)^l ∂uniformUnits) ≤ (l:ℝ)^(-a))

/-- The integer cutoff increases without leaving the proportional range. -/
theorem cutoff_tendsto : Tendsto (fun k : ℕ => k/32) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop (32*b)] with k hk
  omega

/-- Losing a factor at most 64 in the scale changes only the constant. -/
theorem cutoff_power {k l : ℕ} (pos : 0 < k) (h : k ≤ 64*l) {a : ℝ} (ha : 0 ≤ a) :
    (l:ℝ)^(-a) ≤ (64:ℝ)^a * (k:ℝ)^(-a) := by
  have e := rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr pos)
    (show (k:ℝ) ≤ 64*l by exact_mod_cast h) (neg_nonpos.mpr ha)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),Real.rpow_neg (by norm_num)] at e
  rwa [inv_mul_le_iff₀ (by positivity)] at e

/-- Quantitative convergence at individual depths. The first and the
last errors are paid at the same precision l, while the middle error
is exponentially small in l. -/
theorem depth_power_of_decay {a : ℝ} (ha : 0 < a) (le : a ≤ 1) (d : StationaryWords.Quarter.DigitDecay a) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ (∀ x, 0 ≤ f x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
        meanError uniformUnits (treeProfile k) f ≤ C * (k:ℝ)^(-a) := by
  obtain ⟨f,profile,pos,D,pD,b⟩ := quarter_profile_of_decay ha d
  obtain ⟨C,pC,c⟩ := level_power_of_decay ha d
  refine ⟨f,profile,pos,(C+1+D)*64^a,by positivity,?_⟩
  filter_upwards [cutoff_tendsto.eventually b,cutoff_tendsto.eventually c,
    eventually_ge_atTop 32] with k hb hc hk
  let l := k/32
  have one : 1 ≤ l := by unfold l; omega
  have top := (hc (k+1) (by omega)).1 k
  have mid := low_mean (a := a) (by linarith) one (Nat.mul_div_le k 32)
  rw [← level_exact]
  refine (mean_triangle ((treeMass k).integrable _) ((treeMass k).integrable l)
    profile.2.1).trans ?_
  have last := mean_triangle ((treeMass k).integrable l) (stationaryMass.integrable l)
    profile.2.1
  apply (add_le_add top (last.trans (add_le_add mid hb))).trans
  have e := cutoff_power (show 0 < k by omega) (show k ≤ 64*l by unfold l; omega) ha.le
  change C*(l:ℝ)^(-a) + ((l:ℝ)^(-a) + D*(l:ℝ)^(-a)) ≤ _
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ C+1+D by positivity)]

/-- Specialization to the unconditional grid estimate. -/
theorem depth_power {a : ℝ} (ha : 0 < a) (le : a ≤ 53/10000) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ (∀ x, 0 ≤ f x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
        meanError uniformUnits (treeProfile k) f ≤ C * (k:ℝ)^(-a) :=
  depth_power_of_decay ha (by linarith) (StationaryWords.Quarter.grid_decay.weaken le)

/-- Convergence in mean for the ordinary normalized counts. The same density
represents the prescribed stationary probability and is approached
in mean over uniform roots without averaging over the depth. -/
theorem depth_mean :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ DepthMean f ∧
      Tendsto (fun k => ∫ x, |treeProfile k x - f x| ∂uniformUnits) atTop (𝓝 0) := by
  obtain ⟨f,p,_,C,h,b⟩ := depth_power (a := 1/189) (by norm_num) (by norm_num)
  exact ⟨f,p,⟨C,h,b⟩,tendsto_mean_of_power (by norm_num) b⟩

end Collatz.InverseTree
