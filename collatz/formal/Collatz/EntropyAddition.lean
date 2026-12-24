module

public import Collatz.FiniteEntropy
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy gain under addition

Adding two possibly dependent finite random variables. Replacing X
by X+Y permutes each column of the joint law. The entropy gain corrected
by the input mutual information is exactly the output mutual information.
-/

@[expose] public section
noncomputable section
namespace FiniteEntropy
open Real Finset

variable {G : Type*} [Fintype G] [AddCommGroup G] {p : G → G → ℝ}

/-- The joint law of (X+Y,Y). -/
def shear (p : G → G → ℝ) (s y : G) := p (s - y) y

/-- Translating the first coordinate in each column leaves the second marginal unchanged. -/
theorem col_shear (p : G → G → ℝ) : col (shear p) = col p := by
  funext y
  exact (Equiv.subRight y).sum_comp (fun x => p x y)

/-- Columnwise permutations preserve positivity and total probability. -/
theorem Law.shearLaw (h : Law p) : Law (shear p) := by
  refine ⟨fun s y => h.1 (s - y) y, ?_⟩
  unfold row
  rw [sum_comm]
  change ∑ y, col (shear p) y = 1
  rw [col_shear, h.sum_col]

/-- The joint entropy is unchanged because each translation is invertible. -/
theorem gain (p : G → G → ℝ) :
    H (row (shear p)) - H (row p) = info (shear p) - info p := by
  have eq : ∑ s, H (shear p s) = ∑ x, H (p x) := by
    unfold H
    rw [sum_comm, sum_comm (f := fun x y => negMulLog (p x y))]
    exact sum_congr rfl fun y _ => (Equiv.subRight y).sum_comp (fun x => negMulLog (p x y))
  unfold info
  rw [eq, col_shear]
  ring

/-- This bound applies even on histories that fail a small-information test. -/
theorem gain_floor (h : Law p) : -info p ≤ H (row (shear p)) - H (row p) := by
  rw [gain]
  linarith [info_nonneg h.shearLaw]

/-- If Y is independent of both X and X+Y, the distribution of X is
invariant under every difference of two support points of Y. -/
theorem invariant (h : Law p) (hi : info p = 0) (ho : info (shear p) = 0)
    {a b : G} (ha : col p a ≠ 0) (hb : col p b ≠ 0) (x : G) :
    row p (x + (a - b)) = row p x := by
  have shift (y : G) (hy : col p y ≠ 0) (s : G) : row p (s - y) = row (shear p) s := by
    apply mul_right_cancel₀ hy
    have e := (info_zero h.shearLaw).mp ho s y
    rw [col_shear] at e
    rw [← (info_zero h).mp hi]
    exact e
  rw [show x + (a - b) = x + a - b by rw [add_sub_assoc], shift b hb,
      ← shift a ha, add_sub_cancel_right]

/-- A unit generates all residues under addition. -/
theorem constant_of_shift {n : ℕ} [NeZero n] {d : ZMod n} (hd : IsUnit d)
    {f : ZMod n → ℝ} (h : ∀ x, f (x + d) = f x) (x : ZMod n) : f x = f 0 := by
  have aux (k : ℕ) : f (k * d) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]
  have e := aux (x * d⁻¹).val
  rwa [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit d hd, mul_one] at e

/-- Constant probabilities force maximum entropy, in natural logarithms. -/
theorem uniform_entropy {X : Type*} [Fintype X] {f : X → ℝ} {a : ℝ}
    (mass : ∑ x, f x = 1) (flat : ∀ x, f x = a) : H f = log (Fintype.card X) := by
  simp only [flat, sum_const, card_univ, nsmul_eq_mul] at mass
  have eq : a = (Fintype.card X : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  simp only [H, flat, sum_const, card_univ, nsmul_eq_mul, negMulLog_def, ← mul_assoc,
    mul_neg, mass]
  rw [eq, log_inv]
  ring

/-- Distribution after recording a finite label, for example the low trit. -/
def observe {Y T : Type*} [Fintype Y] [DecidableEq T] (tag : Y → T)
    (q : Y → ℝ) (t : T) := ∑ y, if tag y = t then q y else 0

/-- Positive label entropy needs two support points with different labels. -/
theorem two_labels {Y T : Type*} [Fintype Y] [Fintype T] [DecidableEq T]
    {tag : Y → T} {q : Y → ℝ} (mass : ∑ y, q y = 1) (active : 0 < H (observe tag q)) :
    ∃ a b, q a ≠ 0 ∧ q b ≠ 0 ∧ tag a ≠ tag b := by
  obtain ⟨a, ha⟩ : ∃ a, q a ≠ 0 := by
    by_contra! h
    simp [h] at mass
  by_contra! bad
  -- A single supported label would make the observed distribution a point mass.
  have eq (t : T) : observe tag q t = if tag a = t then 1 else 0 := by
    unfold observe
    split
    · next ht =>
        rw [← mass]
        apply sum_congr rfl
        intro y _
        by_cases hy : q y = 0
        · simp [hy]
        · rw [← bad a y ha hy, ht, ite_eq_left rfl]
    · next ht =>
        apply sum_eq_zero
        intro y _
        by_cases hy : q y = 0
        · simp [hy]
        · rw [← bad a y ha hy, ite_eq_right ht]
  have zero : H (observe tag q) = 0 := by
    apply sum_eq_zero
    intro t _
    rw [eq]
    split <;> simp [negMulLog_def]
  exact active.ne' zero

/-- Two different low trits force a unit difference modulo every positive
power of three. A ring homomorphism records the reduction modulo three. -/
theorem unit_difference {n : ℕ} [NeZero n] (tag : ZMod (3 ^ n) →+* ZMod 3)
    {a b : ZMod (3 ^ n)} (h : tag a ≠ tag b) : IsUnit (a - b) := by
  have cop : Nat.Coprime 3 (a - b).val := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    rintro ⟨k, hk⟩
    apply h
    apply sub_eq_zero.mp
    rw [← map_sub, ← ZMod.natCast_zmod_val (a - b), map_natCast, hk, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  have u := (ZMod.isUnit_iff_coprime _ _).mpr (cop.symm.pow_right n)
  rwa [ZMod.natCast_zmod_val] at u

/-- If the sum of input and output information vanishes, active low
digits would force the input entropy to be maximal. -/
theorem positive_cost {n : ℕ} [NeZero n] (tag : ZMod (3 ^ n) →+* ZMod 3)
    {q : ZMod (3 ^ n) → ZMod (3 ^ n) → ℝ} (h : Law q)
    (deficit : H (row q) < log (Fintype.card (ZMod (3 ^ n))))
    (active : 0 < H (observe tag (col q))) : 0 < info q + info (shear q) := by
  by_contra! le
  have i := info_nonneg h
  have o := info_nonneg h.shearLaw
  obtain ⟨a, b, ha, hb, hab⟩ := two_labels h.sum_col active
  have shift := invariant h (by linarith) (by linarith) ha hb
  exact deficit.ne (uniform_entropy h.2 (constant_of_shift (unit_difference tag hab) shift))

end FiniteEntropy
