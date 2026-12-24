module

public import Collatz.UniformRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting paths with few exceptional blocks

Count histories using an allowance for exceptional blocks.
The induction tracks a linear lower bound on the mass remaining
below the allowance, without constructing a space of infinite paths.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree.Rule
open StationaryWords High Finset FiniteMean Real GapBias
variable {m K : ℕ} (R : Rule m K)

/-- Every distinct first list can use its own continuation menu.
The join is injective because the first length is fixed. -/
theorem append_count (x : Root) (n k l : ℕ)
    (fit : ∀ w ∈ R.menu x, time w ≤ l) :
    ∑ w ∈ R.menu x, count k n (R.start x w).stop ≤ count (k + l) (n + m) x := by
  classical
  choose s card ok using fun w => menu_exists k n (R.start x w).stop.val (R.start x w).stop.property
  obtain ⟨t, c, e⟩ := menu_exists (k + l) (n + m) x.val x.property
  unfold count
  simp_rw [← card, ← c, ← card_sigma]
  let j : (Σ _ : Word m, Word n) → Word (n + m) := fun z => Word.join m n (z.1, z.2)
  apply card_le_card_of_injOn j
  · rintro ⟨w, v⟩ h
    obtain ⟨hw, hv⟩ := mem_sigma.mp h
    obtain ⟨a, b⟩ := (ok w v).mp hv
    obtain ⟨z, p⟩ := allowed_path _ _ b
    have d := (R.start x w).path
    rw [R.list_start x hw] at d
    apply (e _).mpr
    constructor
    · change Word.ticks (n + m) (Word.join m n (w, v)) ≤ _
      rw [← time_cast, time, Word.list_join, List.reverse_append, cost_append, Nat.cast_add,
        Nat.cast_add]
      rw [← time_cast] at a
      exact add_le_add a (Nat.cast_le.mpr (fit w hw))
    apply Path.allowed (z := z)
    change Path x (Word.list (n + m) (Word.join m n (w, v))) z
    rw [Word.list_join]
    exact d.append p
  rintro ⟨u, v⟩ _ ⟨w, z⟩ _ eq
  have t := (Word.join m n).injective eq
  exact congrArg (fun p : Word m × Word n => (⟨p.1, p.2⟩ : Σ _ : Word m, Word n)) t

/-- At good states every draw fits the tighter budget k and the
menu supplies at least D choices. A bad block costs at most K. -/
def Offers (g : Root → ℝ) (k : ℕ) (D : ℝ) := ∀ x,
  (g x = 0 ∧ D ≤ (R.menu x).card ∧ ∀ w ∈ R.menu x, time w ≤ k) ∨ g x = 1

variable {g : Root → ℝ} {D : ℝ} {k : ℕ}

/-- Sum one step of the induction over the actual menu. -/
theorem count_step {t L A : ℕ} (hd : 1 ≤ D)
    (ih : ∀ y, D ^ t * ((L : ℝ) - R.earn g t y) ≤
      A * D ^ L * (count (k * t + K * L) (m * t) y : ℝ))
    (x : Root) {l : ℕ} (fit : ∀ w ∈ R.menu x, time w ≤ l) :
    (R.menu x).card * (D ^ t * ((L : ℝ) - R.jump (R.earn g t) x)) ≤
      A * D ^ L * (count (k * t + K * L + l) (m * t + m) x : ℝ) := by
  have sum := sum_le_sum (s := R.menu x) fun w _ => ih (R.start x w).stop
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at sum
  have c := R.append_count x (m * t) (k * t + K * L) l fit
  have h : (0 : ℝ) < (R.menu x).card := Nat.cast_pos.mpr (card_pos.mpr (R.nonempty x))
  have p := zero_le_one.trans hd
  refine le_trans (le_trans ?_ sum) (mul_le_mul_of_nonneg_left (by exact_mod_cast c) (by
      positivity))
  unfold jump draw uniform
  field_simp
  exact le_rfl

/-- L is the remaining allowance, A its original value. The inequality
also applies at L=0 because the right hand side is nonnegative. -/
theorem allowance (hd : 1 ≤ D) (offer : R.Offers g k D) (A t L : ℕ) (le : L ≤ A) (x : Root) :
    D ^ t * ((L : ℝ) - R.earn g t x) ≤ A * D ^ L * (count (k * t + K * L) (m * t) x : ℝ) := by
  have p := zero_le_one.trans hd
  -- A fallback choice spends one allowance and changes the starting root.
  induction t generalizing L x with
  | zero =>
    simp only [pow_zero, earn, sub_zero, one_mul, Nat.mul_zero, count, gaps, Nat.cast_one, mul_one]
    exact (Nat.cast_le.mpr le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hd))
  | succ t ih =>
    rw [earn, Nat.mul_succ, Nat.mul_succ, pow_succ']
    rcases offer x with ⟨zero, size, fit⟩ | bad
    · rw [zero, zero_add, show k * t + k + K * L = k * t + K * L + k by omega, mul_assoc]
      have h := R.count_step hd (ih L le) x fit
      by_cases good : 0 ≤ D ^ t * ((L : ℝ) - R.jump (R.earn g t) x)
      · exact (mul_le_mul_of_nonneg_right size good).trans h
      exact (mul_nonpos_of_nonneg_of_nonpos p (le_of_not_ge good)).trans (by positivity)
    -- At an exceptional root the count needs only one continuation per menu.
    rw [bad]
    have card : (1 : ℝ) ≤ (R.menu x).card := by exact_mod_cast (card_pos.mpr (R.nonempty x))
    cases L with
    | zero =>
      have nonneg (n : ℕ) (z : Root) : 0 ≤ R.earn g n z := by
        induction n generalizing z with
        | zero => exact le_rfl
        | succ n d =>
          rw [earn]
          have a : 0 ≤ g z := by rcases offer z with ⟨e, _⟩ | e <;> linarith
          exact add_nonneg a (div_nonneg (sum_nonneg fun _ _ => d _) (Nat.cast_nonneg _))
      have b : 0 ≤ R.jump (R.earn g t) x :=
        div_nonneg (sum_nonneg fun _ _ => nonneg _ _) (Nat.cast_nonneg _)
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by push_cast; linarith)).trans
        (by positivity)
    | succ L =>
      -- Spend one unit of allowance to replace the usual budget k by K.
      have h := R.count_step hd (ih L (by omega)) x (R.budget x)
      have more := budgetMono (show k * t + K * L + K ≤ k * t + k + K * (L + 1) by
          rw [Nat.mul_succ]; omega)
        (m * t + m) x.val x.property
      rw [Nat.cast_succ,
        show (L : ℝ) + 1 - (1 + R.jump (R.earn g t) x) = L - R.jump (R.earn g t) x by ring,
        mul_assoc, pow_succ', ← mul_assoc (A : ℝ), mul_comm (A : ℝ) D, mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ p
      rw [← mul_assoc (A : ℝ)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr more)
        (by positivity : 0 ≤ A * D ^ L))
      by_cases good : 0 ≤ D ^ t * ((L : ℝ) - R.jump (R.earn g t) x)
      · exact (le_mul_of_one_le_left good card).trans h
      exact (le_of_not_ge good).trans (by positivity)

end Collatz.InverseTree.Rule
