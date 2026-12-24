module

public import Collatz.JointLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joint convergence for ordinary pruned trees. Each leaf at a
fixed tick depth has the same weight. The sum distance to the binomial
law controls every event in the odd count, even if the event changes
with the depth. The null exceptional set concerns infinite ternary
units and can contain every ordinary integer root. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

open Filter Topology

/-- At every finite precision the marked law retains its binomial
total mass. This includes the empty observation at precision zero. -/
theorem marked_mass_total (k n m : ℕ) :
    ∑ z ∈ range (3^n), markedMass k n m z = binomialQuarter k m := by
  induction n with
  | zero => simp [markedMass]
  | succ n ih =>
    rw [sum_children]
    exact (sum_congr rfl fun z _ => marked_children k n m z).trans ih

/-- The normalized layer with any admissible odd count has mean one,
including the two endpoint counts m = 0 and m = k. -/
theorem marked_layer_mean {k m : ℕ} (hm : m ≤ k) :
    (∫ x, markedProfile k m x ∂uniformUnits) = 1 := by
  have p : 0 < binomialQuarter k m := by
    have q := Nat.choose_pos hm
    unfold binomialQuarter
    positivity
  have h : (∫ x, markedLevel k (k+1) m x ∂uniformUnits) = binomialQuarter k m := by
    unfold markedLevel
    rw [integral_mul_const,uniform_level (by omega) _ (marked_nonunit k k m),
      marked_mass_total,div_mul_cancel₀ _ (scale_pos _).ne']
  simp_rw [marked_weight hm] at h
  rw [integral_const_mul] at h
  exact mul_left_cancel₀ p.ne' (h.trans (mul_one _).symm)

/-- At p = 1/4, retain every odd-count layer in the
binomial mean. Both estimates have the same positive density. -/
theorem marked_depth_mean :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ (∀ᵐ x ∂uniformUnits, 0 < f x) ∧
      DepthMean f ∧ MarkedMean f := by
  obtain ⟨f,p,m,_⟩ := joint_limit
  obtain ⟨g,q,d,_⟩ := depth_limits
  have same := p.unique q
  refine ⟨f,p,p.positive,?_,marked_mean_of_joint p ⟨1,by norm_num,by simpa using m⟩⟩
  obtain ⟨C,hC,h⟩ := d
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with k hk
  apply le_trans _ hk
  apply le_of_eq
  exact integral_congr_ae (same.mono fun _ eq => by simp only [eq])

/-- At p = 1/4 the dyadic estimates absorb the logarithmic loss. -/
theorem odd_count_power :
    ∀ᵐ x ∂uniformUnits, ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      oddDistance k x ≤ C * (k:ℝ)^(-(1/191:ℝ)) := by
  obtain ⟨f,p,_,h⟩ := joint_limit
  exact odd_power_of_joint p h

/-- The stated bound with the sixth power of the logarithm. -/
theorem binomial_almost : BinomialAlmost := by
  obtain ⟨f,p,_,h⟩ := joint_limit
  exact binomial_of_joint p h

/-- At almost every fixed root the sum distance tends to zero through
the entire sequence of tick depths. -/
theorem odd_count_limit :
    ∀ᵐ x ∂uniformUnits, Tendsto (fun k => oddDistance k x) atTop (𝓝 0) := by
  filter_upwards [odd_count_power] with x hx
  obtain ⟨C,_,h⟩ := hx
  have decay := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/191)).comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at decay
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => abs_nonneg _) h

/-- In particular, if a uniform root is sampled afresh at every
depth, the distance converges to zero in probability. -/
theorem odd_count_in_probability :
    TendstoInMeasure uniformUnits oddDistance atTop (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_ae _ odd_count_limit
  intro k
  have h : OnLevel (k+1) (oddDistance k) :=
    ⟨fun z => ∑ m ∈ range (k+1),
      |(gaps k m z:ℝ) / leaves k z - binomialQuarter k m|,fun _ => rfl⟩
  exact h.integrable.aestronglyMeasurable

/-- One rate holds simultaneously for every event in the odd count.
The choice of the set may depend on the root and depth. Restricting
to 0 through k loses no possible count. -/
theorem odd_count_events :
    ∀ᵐ x ∂uniformUnits, ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ∀ S : Finset ℕ, S ⊆ range (k+1) →
        |(∑ m ∈ S, (gaps k m (x.val (k+1)):ℝ) / leaves k (x.val (k+1))) -
          ∑ m ∈ S, binomialQuarter k m| ≤ C * (k:ℝ)^(-(1/191:ℝ)) := by
  filter_upwards [odd_count_power] with x hx
  obtain ⟨C,p,h⟩ := hx
  refine ⟨C,p,?_⟩
  filter_upwards [h] with k hk S sub
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans hk)

end Collatz.InverseTree
