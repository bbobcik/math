module

public import Collatz.ConditionalActivity
import Mathlib.Tactic.Linarith

/-!
# Reading ternary digits from the low end

Read trits from the low end of a natural number. The conditioning
history consists of fixed background data and both summands below
the window. Carries therefore depend only on this history.
-/

@[expose] public section
noncomputable section
namespace TritStream
open Information

/-- Prefix of length i, followed by a window of width k. -/
def low (i v : ℕ) := v % 3 ^ i

/-- Skip i low trits and keep the following k as a residue modulo three to the k. -/
def block (i k v : ℕ) : ZMod (3 ^ k) := ↑(v / 3 ^ i)

/-- Compare a longer prefix by checking its low part and the adjacent block separately. -/
theorem split (i k x y : ℕ) :
    low (i + k) x = low (i + k) y ↔ low i x = low i y ∧ block i k x = block i k y := by
  unfold low block
  rw [pow_add, ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    constructor
    · rw [← Nat.mod_mod_of_dvd x (dvd_mul_right (3 ^ i) (3 ^ k)), h,
        Nat.mod_mod_of_dvd y (dvd_mul_right _ _)]
    · unfold Nat.ModEq
      rw [← Nat.mod_mul_right_div_self x, h, Nat.mod_mul_right_div_self]
  rintro ⟨a, b⟩
  unfold Nat.ModEq at b
  rw [Nat.mod_mul, Nat.mod_mul (x := y), a, b]

/-- First trit of a nonempty window. -/
def tag (k : ℕ) [NeZero k] : ZMod (3 ^ k) →+* ZMod 3 :=
  ZMod.castHom (dvd_pow_self 3 (NeZero.ne k)) _

/-- The first trit of a nonempty block is the digit at its starting position. -/
theorem first (i k v : ℕ) [NeZero k] : tag k (block i k v) = block i 1 v := by
  unfold block
  rw [map_natCast]

variable {X I : Type} (d : X → I) (y w : X → ℕ)

/-- Partial knowledge of just one summand. -/
def side (i : ℕ) (x : X) := (d x, low i (y x))

/-- Knowledge of both summands up to the beginning of the window. -/
def hist (i : ℕ) (x : X) := (d x, low i (y x), low i (w x))

/-- Compute the incoming carry from the two low remainders recorded in the history. -/
def carry (i k : ℕ) (u : I × ℕ × ℕ) : ZMod (3 ^ k) :=
  if 3 ^ i ≤ u.2.1 + u.2.2 then 1 else 0

/-- Block addition is exact modulo the block size once the incoming carry is included. -/
theorem addition (i k : ℕ) (x : X) :
    block i k (y x + w x) = block i k (y x) + block i k (w x) +
      carry i k (hist d y w i x) := by
  unfold block carry hist low
  rw [Nat.add_div (Nat.pow_pos (by decide : 0 < 3))]
  simp

/-- The history also determines the low digits of the sum. -/
theorem sum_known (i : ℕ) : Knows (hist d y w i) (side d (y + w) i) := by
  intro x z eq
  simp only [hist, Prod.mk.injEq] at eq
  exact Prod.ext eq.1 (Nat.ModEq.add (show y x ≡ y z [MOD 3 ^ i] from eq.2.1)
    (show w x ≡ w z [MOD 3 ^ i] from eq.2.2))

variable [DecidableEq I] (s : Sample X)

/-- Increase in information about a single summand when a window
is appended. More conditioning can only reduce the increase. -/
theorem side_step {J : Type} [DecidableEq J] (e : X → J) (i k : ℕ)
    (knows : Knows e (side d y i)) :
    s.after e (fun x => block i k (y x)) ≤ s.H (side d y (i + k)) - s.H (side d y i) := by
  have t := s.submodular e (side d y (i + k)) (side d y i)
    (fun x => (e x, block i k (y x))) knows
    (by
      intro x z h
      simp only [side, Prod.mk.injEq, split] at h ⊢
      exact ⟨h.1, h.2.1⟩)
    (by
      intro x z a b
      simp only [side, Prod.mk.injEq, split] at b
      exact Prod.ext a b.2.2)
  unfold Sample.after
  linarith

/-- Learning both windows extends the joint history exactly. -/
theorem joint_step (i k : ℕ) :
    s.after (hist d y w i) (fun x => (block i k (y x), block i k (w x))) =
      s.H (hist d y w (i + k)) - s.H (hist d y w i) := by
  unfold Sample.after
  congr 1
  apply le_antisymm <;> apply s.mono <;> intro x z h <;>
    simp only [hist, Prod.mk.injEq, split] at h ⊢ <;> tauto

/-- Uncertainty of the second prefix given the first and the background. -/
def choices (i : ℕ) := s.H (hist d y w i) - s.H (side d y i)

/-- The sum of the two mutual informations, both conditional on d.
The pairs (y,w) and (y+w,w) have the same joint entropy. -/
def account (i : ℕ) := s.H (side d y i) + s.H (side d (y + w) i) +
  2 * s.H (side d w i) - 2 * s.H (hist d y w i) - 2 * s.H d

/-- Before reading any digits both cumulative quantities vanish. -/
theorem starts : choices d y w s 0 = 0 ∧ account d y w s 0 = 0 := by
  have a (v : X → ℕ) : s.H (side d v 0) = s.H d := by
    apply le_antisymm <;> apply s.mono <;> intro x z h <;> simpa [side, low, Nat.mod_one] using h
  have b : s.H (hist d y w 0) = s.H d := by
    apply le_antisymm <;> apply s.mono <;> intro x z h <;> simpa [hist, low, Nat.mod_one] using h
  unfold choices account
  rw [b, a, a, a]
  constructor <;> linarith

/-- After revealing more of y, at most the new w trit is needed
to reconstruct the next pair of prefixes. -/
theorem choice_step (i : ℕ) :
    choices d y w s (i + 1) - choices d y w s i ≤
      s.after (hist d y w i) (fun x => block i 1 (w x)) := by
  have t := s.submodular (side d y (i + 1)) (fun x => (hist d y w i x, block i 1 (w x)))
    (side d y i) (hist d y w (i + 1))
    (by intro x z h; simp only [side, Prod.mk.injEq, split] at h ⊢; tauto)
    (by intro x z h; simp only [hist, side, Prod.mk.injEq] at h ⊢; tauto)
    (by intro x z a b; simp only [hist, side, Prod.mk.injEq, split] at a b ⊢; tauto)
  unfold choices Sample.after
  linarith

/-- The window charge is nonnegative, and can be paid by the
increase of the account over precisely these k positions. -/
theorem account_step (i k : ℕ) :
    0 ≤ s.payment (hist d y w i) (fun x => block i k (y x)) (fun x => block i k (w x))
      (fun x => block i k (y x + w x)) ∧
    s.payment (hist d y w i) (fun x => block i k (y x)) (fun x => block i k (w x))
      (fun x => block i k (y x + w x)) ≤ account d y w s (i + k) - account d y w s i := by
  constructor
  · apply (s.payment_sum _ _ _ _ (carry i k) (addition d y w i k)).nonneg
    intro j
    rcases (s.weight_pos (hist d y w i) j).eq_or_lt with zero | live
    · simp [← zero]
    apply mul_nonneg live.le
    rw [FiniteEntropy.charge_eq]
    have law := s.table_law (hist d y w i) (fun x => block i k (y x))
      (fun x => block i k (w x)) live
    exact add_nonneg (FiniteEntropy.info_nonneg law) (FiniteEntropy.info_nonneg law.shearLaw)
  have a := side_step d y s (hist d y w i) i k (by
    intro x z h; simp only [hist, side, Prod.mk.injEq] at h ⊢; tauto)
  have b := side_step d w s (hist d y w i) i k (by
    intro x z h; simp only [hist, side, Prod.mk.injEq] at h ⊢; tauto)
  -- Compare the sum and both summands using exactly the same history.
  have c := side_step d (y + w) s (hist d y w i) i k (sum_known d y w i)
  simp only [Pi.add_apply] at c
  unfold Sample.payment account
  rw [joint_step]
  linarith

/-- Extending the revealed prefix never decreases the accumulated account. -/
theorem increasing : Monotone (account d y w s) := by
  intro i j h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have step := account_step d y w s i k
  exact sub_nonneg.mp (step.1.trans step.2)

end TritStream
