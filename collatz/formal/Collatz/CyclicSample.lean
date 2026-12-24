module

public import Collatz.WindowPrediction
import Mathlib.Tactic.FieldSimp

/-!
# Stationary sampling from circular words

Choose a word uniformly and an independent uniform phase. Reading
from phase zero recovers the original data. Averaging over all phases
gives a stationary process with exactly the original average tick cost.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.CyclicSample
open Real Finset
open scoped Fin.NatCast

variable {J : Type} {m : ℕ} [NeZero m] (U : J → Word m)

/-- Move the phase one step around the same word. -/
def shift : Equiv.Perm (J × Fin m) :=
  (Equiv.refl J).prodCongr (Equiv.addRight 1)

/-- Phase zero aligns the reader with the beginning of the sampled word. -/
def origin (j : J) : J × Fin m := (j, 0)

/-- Read the gap at the current phase of the chosen word. -/
def symbol (x : J × Fin m) := (Word.list m (U x.1))[x.2.val]'(by
  rw [Word.length]
  exact x.2.isLt)

/-- Advancing i steps changes only the phase, with wraparound modulo m. -/
theorem phase (j : J) (i : ℕ) :
    (shift (m := m))^[i] (origin j) = (j, (i : Fin m)) := by
  induction i with
  | zero => simp [origin]
  | succ i ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]; rfl

/-- Before wrapping, ordinary prefixes agree with the cyclic reading. -/
theorem prefix_eq (j : J) (i : ℕ) (h : i ≤ m) :
    read shift (symbol U) i (origin j) = (Word.list m (U j)).take i := by
  induction i with
  | zero => simp [read]
  | succ i ih =>
    rw [read_next, ih (by omega), phase, List.take_succ_eq_append_getElem
      (show i < (Word.list m (U j)).length by rw [Word.length]; omega)]
    simp only [symbol, Fin.val_natCast, Nat.mod_eq_of_lt (show i < m by omega)]

/-- An aligned window records the entire chosen word in its original order. -/
theorem recover (j : J) : window shift (symbol U) m (origin j) = U j := by
  apply Word.list_injective
  rw [list_window, prefix_eq U j m le_rfl, List.take_of_length_le (Word.length m _).le]

/-- Count a window's ticks by summing its individual symbols. -/
theorem tick_sum {X : Type} (T : Equiv.Perm X) (f : X → ℕ) (n : ℕ) (x : X) :
    ∑ i ∈ range n, ((f (T^[i] x) : ℝ) + 1) = Word.ticks n (window T f n x) := by
  induction n generalizing x with
  | zero => simp [Word.ticks]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, ih, window, Word.ticks]
    ring

/-- Adding one tick to each gap index converts a full cycle into elapsed time. -/
theorem cost (j : J) :
    ∑ i : Fin m, ((symbol U (j, i) : ℝ) + 1) = Word.ticks m (U j) := by
  have h := tick_sum shift (symbol U) m (origin j)
  rw [← Fin.sum_univ_eq_sum_range, recover] at h
  simpa only [phase, Fin.cast_val_eq_self] using h

variable [Fintype J] [Nonempty J]

/-- Every pair of a history and a phase has the same mass. -/
def weight (_ : J × Fin m) : ℝ := ((Fintype.card J : ℝ) * m)⁻¹

/-- Every word and phase pair receives strictly positive mass. -/
theorem weight_pos (x : J × Fin m) : 0 < weight x :=
  inv_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos m)))

/-- Choose a word and phase uniformly, then repeat that word indefinitely. -/
def law := periodic shift (symbol U) weight

/-- A common time budget bounds the mean per gap. -/
theorem bounded {L : ℕ} (limit : ∀ j, Word.ticks m (U j) ≤ L) :
    Bounded ((L : ℝ) / m) (law U) := by
  have a : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have b : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  apply bounded_periodic _ _ _ (fun x => (weight_pos x).le) _ (fun _ => rfl)
  · unfold weight
    rw [← mul_sum, Fintype.sum_prod_type, inv_mul_le_iff₀ (mul_pos a b)]
    calc
      _ ≤ ∑ _ : J, (L : ℝ) := sum_le_sum fun j _ => (cost U j).le.trans (limit j)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  · simp only [weight, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, mul_inv_cancel₀ (mul_pos a b).ne']

/-- The sum over positions and histories is the sample size times
the conditional entropy of a random window. -/
theorem total_loss (h : law U ∈ domain) (k : ℕ) :
    ∑ i ∈ range m, lossAt shift (symbol U) weight origin k i =
      ((Fintype.card J : ℝ) * m) * residual (law U) k := by
  have eq := prediction_cost shift (symbol U) weight h k
  rw [law, ← eq]
  unfold lossAt weight
  rw [← mul_sum, mul_inv_cancel_left₀ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr (NeZero.pos m))).ne', Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range,
        sum_comm]
  simp only [phase, Fin.cast_val_eq_self]

/-- The same law works at every window size through the original length. -/
theorem estimate {L : ℕ} (hl : 0 < L) (limit : ∀ j, Word.ticks m (U j) ≤ L)
    (inj : Function.Injective U) (same : ∀ a b, digits m (U a) = digits m (U b))
    {k : ℕ} (hk : k ≤ m) :
    k * log (Fintype.card J) - 2 * (k : ℝ) ^ 2 * log L ≤ m * residual (law U) k := by
  have h : law U ∈ domain := ⟨_, bounded U limit⟩
  have small (i : ℕ) (_ : i < m) (j : J) : symbol U (shift^[i] (origin j)) < L := by
    rw [phase]
    have le := single_le_sum (f := fun t : Fin m => (symbol U (j, t) : ℝ) + 1)
      (fun t _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) (mem_univ (i : Fin m))
    rw [cost] at le
    exact_mod_cast (show (symbol U (j, (i : Fin m)) : ℝ) < L by linarith [limit j])
  -- Average over the random origin only after accounting for windows that cross the join.
  have full := all_phases shift (symbol U) weight origin weight_pos h hk hl small
    (by intro a b e; apply inj; rw [← recover U a, ← recover U b]
        exact Word.list_injective m (by rwa [list_window, list_window]))
    (by intro a b; rw [recover, recover]; exact same a b)
  rw [total_loss U h] at full
  apply (mul_le_mul_iff_right₀ (show 0 < (Fintype.card J : ℝ) from Nat.cast_pos.mpr
      Fintype.card_pos)).mp
  linarith

end StationaryWords.CyclicSample
