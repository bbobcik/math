module

public import Collatz.PatternMeans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! If no heavy layer lies inside an event, the event loses a positive
exponential rate even after summing over the k+1 possible odd counts.
This also gives the uniform upper growth bound for the weighted tree. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Filter Real Finset
open scoped Classical

/-- An event with a uniform exponential loss relative to rate r. -/
def RarePaths (D : Tilt) (r : ℝ) (P : ℕ → List Bool → Prop) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 →
    pathMass D.w ((paths k z).filter (P k)) ≤ exp ((r-η)*k)

/-- Sum the bounds on the separate odd counts. This argument also works
when no layer at all achieves the specified rate. -/
theorem rare_of_layers {D : Tilt} {r : ℝ} (P : ℕ → List Bool → Prop)
    (test : OnLarge D r (fun k s => ¬∀ b ∈ s, P k b)) : RarePaths D r P := by
  obtain ⟨η,pos,h⟩ := test
  refine ⟨η/2,half_pos pos,?_⟩
  filter_upwards [h,Growth.linearCost (half_pos pos)] with k ok cost z hz
  let s := (paths k z).filter (P k)
  let f (m : ℕ) := s.filter (fun b => b.count true = m)
  have sub : s ⊆ (range (k+1)).biUnion f := by
    intro b hb
    have le : b.count true ≤ k := List.count_le_length.trans_eq
      (length_of_mem_paths (mem_filter.mp hb).1)
    exact mem_biUnion.mpr ⟨b.count true,mem_range.mpr (by omega),mem_filter.mpr ⟨hb,rfl⟩⟩
  have bound (m) (hm : m ∈ range (k+1)) : pathMass D.w (f m) ≤ exp ((r-η)*k) := by
    by_contra! big
    apply ok z m hz (Nat.le_of_lt_succ (mem_range.mp hm)) (f m)
      (fun _ hb => (mem_filter.mp (mem_filter.mp hb).1).1)
      (fun _ hb => (mem_filter.mp hb).2) big.le
    exact fun _ hb => (mem_filter.mp (mem_filter.mp hb).1).2
  apply (pathMass_mono D.pos.le sub).trans
  apply (pathMass_biUnion_le D.pos.le _ _).trans
  apply (sum_le_sum bound).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  apply (mul_le_mul_of_nonneg_right cost (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

/-- The union of two exponentially small events is exponentially small. -/
theorem RarePaths.or {D : Tilt} {r : ℝ} {P Q : ℕ → List Bool → Prop}
    (a : RarePaths D r P) (b : RarePaths D r Q) :
    RarePaths D r (fun k v => P k v ∨ Q k v) := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,g⟩ := b
  let c := min d e / 2
  have hc : 0 < c := half_pos (lt_min hd he)
  refine ⟨c,hc,?_⟩
  filter_upwards [h,g,Growth.linearCost hc,eventually_ge_atTop 1] with k hk gk pay one z hz
  apply (pathMass_mono D.pos.le (t := (paths k z).filter (P k) ∪ (paths k z).filter (Q k))
    (by intro v hv; simp only [mem_filter,mem_union] at hv ⊢; tauto)).trans
  apply (pathMass_union_le D.pos.le _ _).trans
  apply (add_le_add (hk z hz) (gk z hz)).trans
  have cost : 2 ≤ exp (c*k) := by
    have l : (1:ℝ) ≤ k := by exact_mod_cast one
    linarith
  have cap (x : ℝ) (le : 2*c ≤ x) : exp ((r-x)*k) ≤ exp ((r-2*c)*k) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  apply (add_le_add (cap d (by unfold c; linarith [min_le_left d e]))
    (cap e (by unfold c; linarith [min_le_right d e]))).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right cost (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

/-- The weighted upper growth rate for the entire subcritical interval. -/
theorem weighted_upper (D : Tilt) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 → weighted D.w k z ≤ exp ((D.t+ε)*k) := by
  let r := D.t + ε
  have hi : D.t < r := by unfold r; linarith
  obtain ⟨d,hd,test⟩ := anchored_mean D hi.le [] one_pos
  have rare : RarePaths D r (fun _ _ => True) := by
    apply rare_of_layers
    refine ⟨d,hd,?_⟩
    filter_upwards [test] with k ok z m hz mk s hs hc big _
    exact hi.ne (ok z m hz mk s hs hc big).1.symm
  obtain ⟨c,pos,h⟩ := rare
  filter_upwards [h] with k ok z hz
  have cap := ok z hz
  simp only [filter_true,pathMass_paths] at cap
  exact cap.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (sub_le_self r pos.le) (Nat.cast_nonneg _)))

/-- Include short initial and terminal pieces. The constant absorbs
every length below the uniform threshold. -/
theorem weighted_all_upper (D : Tilt) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ k z : ℕ, z%3 ≠ 0 → weighted D.w k z ≤ B*exp ((D.t+ε)*k) := by
  obtain ⟨K,big⟩ := eventually_atTop.1 (weighted_upper D he)
  have one : 1 ≤ 1 + D.w := by linarith [D.pos]
  have low : 1 ≤ (1+D.w)^K := one_le_pow₀ one
  refine ⟨(1+D.w)^K,zero_lt_one.trans_le low,?_⟩
  have crude (k z : ℕ) : weighted D.w k z ≤ (1+D.w)^k := by
    induction k generalizing z with
    | zero => simp [weighted]
    | succ k ih =>
      rw [weighted,pow_succ',add_mul,one_mul]
      apply add_le_add (ih _)
      split
      · exact mul_le_mul_of_nonneg_left (ih _) D.pos.le
      exact mul_nonneg D.pos.le (pow_nonneg (zero_le_one.trans one) _)
  intro k z hz
  rcases le_total K k with late | early
  · exact (big k late z hz).trans (le_mul_of_one_le_left (exp_pos _).le low)
  exact (crude k z).trans ((pow_le_pow_right₀ one early).trans (le_mul_of_one_le_right
    (zero_le_one.trans low) (one_le_exp_iff.mpr (mul_nonneg (add_pos D.t_pos he).le
      (Nat.cast_nonneg _)))))

end Collatz.InverseTree
