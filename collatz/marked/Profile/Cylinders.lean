import Profile.Limit

/-!
# Applegate–Lagarias class averages

There are two indices. k is the depth in the tree. n+1 is the number
of ternary digits held fixed in the root. The upstream theorem gives
the k-limit at *fixed* n. We show that these limits approach the same
profile uniformly as n grows. In particular we may compare extremes
of the averages with extremes of the levels themselves.

The type Target is the set of all signed integer units. There is no
choice here of a single representative that must work at all precisions.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Filter Finset ApplegateLagarias
open Ternary.Critical (Target W finiteMean finiteMean_limit child child_val
  classMean_eq_sum P_iterate_countStar)
open scoped Topology

/-- At fixed precision the class mean is the average of our actual
normalized counts on 3^k lifts. Some lifts may be redundant. Repeating
a full period does not change the average. -/
theorem lift_average (n k : ℕ) (t : Target) :
    finiteMean n k t =
      (∑ i ∈ range (3^k), total k (child n t i).val) / (3:ℝ)^k := by
  unfold finiteMean
  rw [classMean_eq_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [P_iterate_countStar, total_eq _ _ (child n t i).property]
  rfl

/-- In particular, this supplies the original limit of congruence-class
averages. The range is over all lifts needed in one period when k ≥ n. -/
theorem class_limit (n : ℕ) (t : Target) :
    Tendsto (fun k : ℕ => (3/4:ℝ)^k *
      (∑ i ∈ range (3^(k-n)), (countStar k (t.val+i*3^(n+1)) : ℝ)) / (3:ℝ)^(k-n))
      atTop (𝓝 (W n t)) :=
  Ternary.Critical.countStar_class_limit n t

/-- If all profile values on one cylinder lie in [l,u], the class limit
does too. The interval is fixed while the number of lifts grows. The
finite-depth error may therefore be passed through the average. -/
theorem class_interval (n : ℕ) (t : Target) (l u : ℝ)
    (h : ∀ i : ℤ, l ≤ profile (child n t i).val ∧ profile (child n t i).val ≤ u) :
    l ≤ W n t ∧ W n t ≤ u := by
  obtain ⟨B,c,_,hc,_,he⟩ := uniform_total
  -- The number of lifts varies with k. First bound each term by the same
  -- interval enlarged by the uniform error. Division cancels the number of terms
  -- exactly.
  have hfin (k : ℕ) : l - B * rate c k ≤ finiteMean n k t ∧
      finiteMean n k t ≤ u + B * rate c k := by
    rw [lift_average, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have const (v : ℝ) : (∑ _i ∈ range (3^k), v) = v * (3:ℝ)^k := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    rw [← const, ← const]
    constructor <;> apply sum_le_sum <;> intro i _ <;>
      linarith only [(h i).1, (h i).2, (abs_le.mp (he k (child n t i).val)).1,
        (abs_le.mp (he k (child n t i).val)).2]
  have hz : Tendsto (fun k => B * rate c k) atTop (𝓝 0) := by
    simpa using (rate_zero hc).const_mul B
  have ha := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hz)
    (finiteMean_limit n t) (.of_forall fun k => (hfin k).1)
  have hb := le_of_tendsto_of_tendsto (finiteMean_limit n t)
    (tendsto_const_nhds.add hz) (.of_forall fun k => (hfin k).2)
  simpa only [sub_zero,add_zero] using And.intro ha hb

/-- All lifted roots agree in the first n+1 ternary digits. The limit
of their averages differs from f at the central root by at most the
same oscillation bound as between any two roots in the class. -/
theorem uniform_classes :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ n : ℕ, ∀ t : Target, |W n t - profile t.val| ≤ B * rate c n := by
  obtain ⟨B,c,hB,hc,h⟩ := trit_modulus
  refine ⟨B,c,hB,hc,?_⟩
  intro n t
  -- Every lift agrees with the chosen root in the first n+1 trits. Thus the
  -- modulus of continuity controls even lifts that move with k.
  have h' (i : ℤ) := h n t.val (child n t i).val t.property (child n t i).property
    (by rw [child_val,add_sub_cancel_left]; exact dvd_mul_left _ _)
  have hb := class_interval n t (profile t.val - B*rate c n) (profile t.val + B*rate c n)
    (fun i => by have hi := abs_le.mp (h' i); constructor <;> linarith)
  exact abs_le.mpr (by constructor <;> linarith)

/-- A quantitative diagonal comparison. In particular choosing n=k
matches normalized individual levels to the class limits at their own
full precision. Nothing forces k and n to grow at comparable rates. -/
theorem diagonal :
    ∃ A B c r : ℝ, 0 < A ∧ 0 < B ∧ 0 < c ∧ 0 < r ∧
      ∀ n k : ℕ, ∀ t : Target,
      |(3/4:ℝ)^k * (countStar k t.val : ℝ) - W n t| ≤ A * rate c k + B * rate r n := by
  -- Compare both quantities with the same profile. No relation between the two
  -- indices is required, even when the precision exceeds the depth.
  obtain ⟨A,c,hA,hc,_,ha⟩ := uniform_total
  obtain ⟨B,r,hB,hr,hb⟩ := uniform_classes
  refine ⟨A,B,c,r,hA,hB,hc,hr,?_⟩
  intro n k t
  rw [← total_eq k _ t.property]
  exact (abs_sub_le _ (profile t.val) _).trans
    (add_le_add (ha k _) ((abs_sub_comm _ _).trans_le (hb n _)))

end Collatz.Profile
