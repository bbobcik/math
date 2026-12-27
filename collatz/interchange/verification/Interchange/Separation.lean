module

public import Interchange.Signed
public import Mathlib.Tactic.GCongr

/-! A long run forces an exact match. These lemmas separate a small
interval containing the possible endpoint from every signed displacement
except −1. No bound on the number of even visitor ticks occurs here. -/
@[expose] public section
namespace Collatz.Interchange

private theorem scale_bound {a y : ℕ} (ha : 1 < a) (hy : 0 < y) :
    4*(y+a) ≤ 3*a*(y+1) := by
  nlinarith only [Nat.mul_le_mul_right y (show 2 ≤ a by omega), Nat.mul_le_mul_left a hy]

/-- A negative displacement of magnitude r greater than one costs
strictly more than the given square budget. -/
private theorem costly {a y r l p b : ℕ} (ha : 1 < a) (hy : 0 < y)
    (e : y+a = 2^l*b) (growth : 8^p*potential a ≤ 4^l*potential r) :
    8^p*b^2 < r^2*(y+1)^2 := by
  have hs : 9*(y+a)^2 < potential a*(y+1)^2 := by
    have le := Nat.pow_le_pow_left (scale_bound ha hy) 2
    have bound := Nat.mul_le_mul_right ((y+1)^2) (bounds a).1
    have hp : 0 < (y+a)^2 := by positivity
    nlinarith only [le,bound,hp]
  rw [e,mul_pow,← pow_mul, Nat.mul_comm l, pow_mul] at hs
  have ht := growth.trans (Nat.mul_le_mul_left _ (bounds r).2)
  apply Nat.lt_of_mul_lt_mul_left (a := 9*4^l)
  calc
    _ = 8^p*(9*(4^l*b^2)) := by ring
    _ < 8^p*(potential a*(y+1)^2) := Nat.mul_lt_mul_of_pos_left hs (by positivity)
    _ = 8^p*potential a*(y+1)^2 := by ring
    _ ≤ 4^l*(9*r^2)*(y+1)^2 := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

/-- Write the exact comparison term at the final cut as 3^p b.
Here C is the visitor suffix slope numerator and A bounds the original
suffix offset. The lower bound on the cut permits displacement at most R
in the negative direction. -/
theorem isolate {y l b C A R : ℕ} (hy : 0 < y) (hc : 0 < C)
    (upper : C*(height y l+1) ≤ C*(3^odds y l*b)+A)
    (lower : 3^odds y l*b ≤ height y l+R)
    (price : (y+1)*A ≤ C*(3^odds y l*b))
    (size : R^2*(y+1)^2 ≤ 8^odds y l*b^2) :
    height y l+1 = 3^odds y l*b := by
  by_cases cut : y < 2^l*b
  · obtain ⟨a,eq⟩ := Nat.exists_eq_add_of_lt cut
    have sub : y+(a+1) = 2^l*b := by omega
    obtain ⟨h,est⟩ := subtract_path (a := a+1) (Nat.succ_pos a) sub
    have positive : 0 < mag^[l] (a+1) := by
      clear h est sub eq cut upper lower price size
      induction l with
      | zero => exact Nat.succ_pos _
      | succ l ih => rw [Function.iterate_succ_apply']; exact mag_pos ih
    by_cases large : 1 < mag^[l] (a+1)
    · obtain ⟨gt,g⟩ := est large
      have small : mag^[l] (a+1) ≤ R := by omega
      exact False.elim ((costly gt hy sub g).not_ge
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small 2)).trans size))
    · omega
  · have le := Nat.le_of_not_gt cut
    have e : 3^odds y l*(y+1) ≤ 2^l*(height y l+1) := by
      let w := InverseTree.forwardBits l y
      have hw : w.length = l := InverseTree.forwardBits_length _ _
      have h := shifted_affine (n := y) (w := w) ⟨hy,by rw [hw]⟩
      rw [hw] at h
      rw [h]
      exact Nat.le_add_right _ _
    have k : C*3^odds y l ≤ 2^l*A := by
      have lo := Nat.mul_le_mul_left C ((Nat.mul_le_mul_left _ (Nat.succ_le_succ le)).trans e)
      have hi := Nat.mul_le_mul_left (2^l) upper
      rw [mul_left_comm C (2^l)] at lo
      have all := lo.trans hi
      rw [Nat.mul_succ,mul_add,mul_add,mul_left_comm (3^odds y l),
        mul_left_comm C (2^l)] at all
      exact Nat.le_of_add_le_add_left all
    have bound := Nat.mul_le_mul_right b k
    rw [mul_assoc, mul_right_comm (2^l)] at bound
    have lt : 0 < A := by
      by_contra! h
      have : A = 0 := by omega
      rw [this, mul_zero] at k
      have : 0 < C*3^odds y l := by positivity
      omega
    exact False.elim ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le le) lt).not_ge
      (price.trans bound))

end Collatz.Interchange
