import Profile.Finish

/-!
# A lower bound for a moving binomial mass

A bound on absolute errors is insufficient for conditioning. We must
know how much division by the mass of the chosen total m can cost.

Write a = (√k + |m−k/4|)/k. On the interval joining m to a mode,
the ratio of any two adjacent masses in either direction is at most
exp(16 a). There are at most 2 k a steps. The elementary lower bound
1/(k+1) for the mode is enough, so we need no uniform Stirling formula
away from the central bin.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open Real Finset

/-- The natural small parameter at this prescribed total. Its square
has order 1/k + (m−k/4)²/k². -/
def scale (k m : ℕ) : ℝ := (√(k:ℝ) + |center k m|) / k

/-- Multiply back by k, used throughout at a strictly positive horizon. -/
theorem scale_mul {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (k:ℝ) * scale k m = √(k:ℝ) + |center k m| :=
  mul_div_cancel₀ _ (by positivity)

/-- In particular the square of the scale is at least 1/k. -/
theorem scale_lower {k : ℕ} (hk : 0 < k) (m : ℕ) :
    1 ≤ (k:ℝ) * scale k m ^ 2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by positivity)
  rw [← mul_assoc,← sq,← mul_pow,scale_mul hk,mul_one]
  nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) k),
    mul_nonneg (sqrt_nonneg (k:ℝ)) (abs_nonneg (center k m)),sq_nonneg |center k m|]

/-- An elementary law of large numbers is not needed here. The unit
mass is distributed over k+1 bins and one of them is a mode. -/
theorem peak_lower (k : ℕ) : 1 ≤ ((k:ℝ)+1) * chance k ((k+1)/4) := by
  have he := smooth_sum k 0 (fun _ => 1) (k+1) (by omega)
  simp only [smooth_const,one_mul,smooth_single] at he
  refine he.trans_le ?_
  refine (sum_le_sum (s:=range (k+1)) (fun i _ => peak k i)).trans ?_
  simp

/-- A common relative bound for the two factors in the adjacent-bin
identity. This lemma is used once for each direction of travel. -/
private theorem compare {a k u v p q : ℝ} (hk : 0 < k) (ha : 0 ≤ a)
    (hu : k/4 ≤ u) (hv : v-u ≤ 4*(k*a)) (he : u*p = v*q) (hq : 0 ≤ q) :
    p ≤ exp (16*a) * q := by
  have h : v ≤ u * exp (16*a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
    nlinarith only [hv,mul_le_mul_of_nonneg_right hu ha]
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith)
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hq

/-- The centered counts at the two ends of the edge suffice. The
denominator in either direction is at least k/4 throughout this region. -/
private theorem edge {k i : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hs : a ≤ 1/8)
    (hl : |center k i| ≤ k*a) (hr : |center k (i+1)| ≤ k*a) :
    chance k (i+1) ≤ exp (16*a) * chance k i ∧
    chance k i ≤ exp (16*a) * chance k (i+1) := by
  have h := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) k)
  simp only [center,Nat.cast_succ,abs_le] at hl hr
  constructor
  · exact compare (k:=(k:ℝ)) (by exact_mod_cast hk) ha (by linarith) (by linarith)
      (adjacent k i) (by rw [binomial]; positivity)
  · exact compare (k:=(k:ℝ)) (by exact_mod_cast hk) ha (by linarith) (by linarith)
      (adjacent k i).symm (by rw [binomial]; positivity)

/-- Chain the edge inequalities in both directions. Every intermediate
centered count is between the two given endpoint values. -/
private theorem chain {k i j : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hs : a ≤ 1/8)
    (hij : i ≤ j) (hi : |center k i| ≤ k*a) (hj : |center k j| ≤ k*a) :
    chance k j ≤ exp (16*a*((j:ℝ)-i)) * chance k i ∧
    chance k i ≤ exp (16*a*((j:ℝ)-i)) * chance k j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hm : |center k j| ≤ k*a := by
      simp only [center,Nat.cast_succ,abs_le] at hi hj ⊢
      constructor <;> linarith [Nat.cast_le (α:=ℝ) |>.mpr hij]
    obtain ⟨hl,hr⟩ := edge hk ha hs hm hj
    obtain ⟨h₁,h₂⟩ := ih hm
    rw [Nat.cast_succ,show 16*a*((j:ℝ)+1-i) = 16*a+16*a*((j:ℝ)-i) by ring,exp_add]
    constructor
    · rw [mul_assoc]
      exact hl.trans (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
    · rw [mul_comm (exp (16*a)),mul_assoc]
      exact h₂.trans (mul_le_mul_of_nonneg_left hr (exp_pos _).le)

/-- The price of conditioning. The mode can lie on either side of m,
and the proof also covers a tie between two modes. -/
theorem inverse_mass {k m : ℕ} (hk : 0 < k) (hs : scale k m ≤ 1/8) :
    1 / chance k m ≤ ((k:ℝ)+1) * exp (32 * k * scale k m ^ 2) := by
  let a := scale k m
  let b := (k+1)/4
  have ha : 0 ≤ a := by unfold a scale; positivity
  have hi : |center k m| ≤ k*a := by
    rw [show (k:ℝ)*a = _ from scale_mul hk m]
    exact le_add_of_nonneg_left (sqrt_nonneg _)
  have he : 1 ≤ √(k:ℝ) := by
    rw [one_le_sqrt]; exact_mod_cast hk
  have hb : |center k b| ≤ k*a := by
    have h₁ : 4*(b:ℝ) ≤ k+1 := by exact_mod_cast (show 4*b ≤ k+1 by unfold b; omega)
    have h₂ : (k:ℝ) ≤ 4*b+3 := by exact_mod_cast (show k ≤ 4*b+3 by unfold b; omega)
    rw [show (k:ℝ)*a = _ from scale_mul hk m,center,abs_le]
    constructor <;> linarith [abs_nonneg (center k m)]
  -- At most 2ka adjacent moves. Even the product of their worst
  -- comparison factors costs only exp(32 k a²).
  have hc : chance k b ≤ exp (32 * k * a^2) * chance k m := by
    have hp : 0 ≤ chance k m := by rw [binomial]; positivity
    rcases le_total m b with h|h
    · refine (chain hk ha hs h hi hb).1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hp)
      rw [center,abs_le] at hi hb
      nlinarith only [mul_le_mul_of_nonneg_left (show (b:ℝ)-m ≤ 2*(k*a) by linarith) ha]
    · refine (chain hk ha hs h hb hi).2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hp)
      rw [center,abs_le] at hi hb
      nlinarith only [mul_le_mul_of_nonneg_left (show (m:ℝ)-b ≤ 2*(k*a) by linarith) ha]
  have hm : m ≤ k := by
    rw [center,abs_le] at hi
    have e := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) k)
    exact_mod_cast (show (m:ℝ) ≤ k by change a ≤ _ at hs; unfold a at hi; linarith)
  rw [div_le_iff₀ (chance_pos hm),mul_assoc]
  exact (peak_lower k).trans (mul_le_mul_of_nonneg_left hc (by positivity))

end Collatz.Profile.Given
