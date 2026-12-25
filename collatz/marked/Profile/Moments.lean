import Profile.Coupling

/-!
# All fixed moments on the same pair of words

The supremum is an integer between zero and the horizon. Bound its
m-th power by a sum of weighted tail indicators before averaging.
This argument needs one joint law for every threshold at once. The
result also chooses the joint law before the exponent m.

Adding one to the maximum avoids any convention about 0^0 and gives
a convenient upper bound for moments of nonintegral positive orders
by rounding the order up in the final lemma.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Finset MathFind.Bridge

/-- Take the absolute value of a signed difference *after* subtracting.
The range through k includes the empty prefix and the full words. -/
def largest (k : ℕ) (p : Pair) : ℕ :=
  (range (k+1)).sup (fun j => (gap p j).natAbs)

/-- This horizon bound holds even if the two supplied lists are shorter
than k. Each prefix count lies in the same interval [0,j]. -/
theorem largest_le (k : ℕ) (p : Pair) : largest k p ≤ k := by
  apply Finset.sup_le
  intro j hj
  have h := mem_range.mp hj
  have h₁ := prefix_le p.1 j
  have h₂ := prefix_le p.2 j
  unfold gap
  omega

/-- The arithmetic test used in the coupling is precisely strict
exceedance of this maximum. Either coordinate may have more ones. -/
theorem event_eq (k u : ℕ) (p : Pair) :
    event k u p = if u < largest k p then 1 else 0 := by
  have he : u < largest k p ↔ ∃ j ≤ k, apart p j u := by
    rw [largest, Finset.lt_sup_iff]
    simp only [mem_range,Nat.lt_succ_iff]
    apply exists_congr
    intro j
    unfold gap apart
    omega
  unfold event
  split
  next h => rw [ite_eq_left (he.mpr h)]
  next h => rw [ite_eq_right (mt he.mp h)]

/-- At a positive maximum D, the term with u = D−1 alone suffices.
At D = 0 the leading one suffices. There is no need to change the
probability law when choosing the largest contributing index. -/
private theorem majorize (k m : ℕ) (p : Pair) :
    (1+(largest k p : ℝ))^m ≤
      (1 + ∑ u ∈ range k, (2+(u:ℝ))^m • event k u : Pair → ℝ) p := by
  simp only [Pi.add_apply,Pi.one_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,event_eq]
  have h (u : ℕ) (_ : u ∈ range k) :
      0 ≤ (2+(u:ℝ))^m * (if u < largest k p then (1:ℝ) else 0) := by
    split <;> positivity
  cases he : largest k p with
  | zero =>
    rw [Nat.cast_zero,add_zero,one_pow]
    simp
  | succ i =>
    have hi : i ∈ range k := mem_range.mpr (by have := largest_le k p; omega)
    have hm := single_le_sum h hi
    rw [he,ite_eq_left (Nat.lt_succ_self i),mul_one] at hm
    rw [Nat.cast_succ, show 1+((i:ℝ)+1) = 2+i by ring]
    exact hm.trans (le_add_of_nonneg_left zero_le_one)

/-- The bound is a function of the moment order alone. All integer
orders are controlled simultaneously on one coupling at each root
and depth. The dependence on the order need not be small. -/
theorem moments :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K : ℕ → ℝ, ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      ∃ J : Finite.Form Pair, Joint k x J ∧
        (∀ u : ℕ, J (event k u) ≤ C * rate c u) ∧ ∀ m : ℕ,
        J (fun p => (1+(largest k p : ℝ))^m) ≤ K m := by
  obtain ⟨C,c,hC,hc,h⟩ := coupling
  have hs := rate_sum (show 0 < c/2 by positivity)
  let A := fun m : ℕ => C * Real.exp ((m:ℝ)^2 / (2*c))
  -- The polynomial weight costs half the exponent. The remaining
  -- series is independent of the horizon and of the integer root.
  refine ⟨C,c,hC,hc,fun m => 1 + A m * ∑' i, rate (c/2) i,?_⟩
  intro k x hx
  obtain ⟨J,hj,he⟩ := h k x hx
  refine ⟨J,hj,he,?_⟩
  intro m
  have ha : 0 < A m := by unfold A; positivity
  have unit : J 1 = 1 := (hj.right 1).trans (trials_law k).unit
  refine (hj.pos.mono (fun p _ => majorize k m p)).trans ?_
  rw [map_add,unit,map_sum]
  apply add_le_add_right
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (range k) (fun u _ => (rate_pos _ _).le)) ha.le)
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [map_smul,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (he u) (by positivity : 0 ≤ (2+(u:ℝ))^m)).trans ?_
  unfold A
  rw [mul_left_comm,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (rate_weight hc m u) hC.le

/-- The same joint distribution has the tail estimate and every
positive real moment bound. First enlarge the base by one so that
rounding the exponent upward can only increase the integrand. -/
theorem real_moments :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K : ℝ → ℝ, ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      ∃ J : Finite.Form Pair, Joint k x J ∧
        (∀ u : ℕ, J (event k u) ≤ C * rate c u) ∧ ∀ a : ℝ, 0 < a →
        J (fun p => (largest k p : ℝ)^a) ≤ K a := by
  obtain ⟨C,c,hC,hc,K,h⟩ := moments
  refine ⟨C,c,hC,hc,fun a => K ⌈a⌉₊,?_⟩
  intro k x hx
  obtain ⟨J,hj,ht,hm⟩ := h k x hx
  refine ⟨J,hj,ht,?_⟩
  intro a ha
  refine le_trans (hj.pos.mono ?_) (hm ⌈a⌉₊)
  intro p _
  have hn := Nat.cast_nonneg (α:=ℝ) (largest k p)
  refine (Real.rpow_le_rpow hn (le_add_of_nonneg_left zero_le_one) ha.le).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hn) (Nat.le_ceil a)

end Collatz.Profile
