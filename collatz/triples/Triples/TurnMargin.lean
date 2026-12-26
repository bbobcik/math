module

public import Triples.SuffixTurn
public import Triples.Lower
import Mathlib.Tactic.Linarith

/-!
# A uniform excess for the other returns (Section 8)

For positive returns the next integer above p times the logarithmic
slope gives a uniform margin over bounded periods. On negative
returns integrality of three times the count gives a second margin.
Summing complete turns leaves at most the initial interval and one
turn uncovered.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Real Grid

/-- Choose one positive margin for all periods up to B. It must accommodate both the
growth comparison and the unit of strict surplus on a return. -/
theorem return_margins (B : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ p : ℕ, 0 < p → p ≤ B → δ*p ≤ 1 ∧
    ∀ g : ℕ, (3 : ℤ)^p < 2^g → (slope+δ)*p ≤ g := by
  induction B with
  | zero => exact ⟨1,by norm_num,le_rfl,fun _ _ _ => by omega⟩
  | succ B ih =>
    obtain ⟨d,hd,le,old⟩ := ih
    let r : ℝ := ↑(B+1 : ℕ)
    let k := ⌊slope*r⌋₊+1
    have pos : 0 < r := by unfold r; positivity
    have above : slope*r < k := by simpa [k] using Nat.lt_floor_add_one (slope*r)
    let δ := min d (min (1/r) ((k-slope*r)/r))
    have small : δ ≤ d := min_le_left _ _
    have good : 0 < δ := by have := sub_pos.mpr above; unfold δ; positivity
    refine ⟨δ,good,small.trans le,?_⟩
    intro p hp bound
    rcases Nat.eq_or_lt_of_le bound with eq | low
    · subst p
      have l := (le_div_iff₀ pos).mp ((min_le_right _ _).trans (min_le_left _ _) :
        δ ≤ 1/r)
      have u := (le_div_iff₀ pos).mp ((min_le_right _ _).trans (min_le_right _ _) :
        δ ≤ (k-slope*r)/r)
      refine ⟨l,?_⟩
      intro g gt
      have logcmp := log_lt_log (by positivity)
        (show (3 : ℝ)^(B+1) < 2^g by exact_mod_cast gt)
      rw [log_pow,log_pow] at logcmp
      have lp : 0 < log 2 := log_pos (by norm_num)
      have cmp : slope*r < g := by
        unfold slope r
        rw [div_mul_eq_mul_div,div_lt_iff₀ lp,mul_comm (log 3)]
        exact logcmp
      have kg : k ≤ g := Nat.succ_le_of_lt (by
        by_contra! e
        have sp : 0 ≤ slope := by linarith [slope_bounds.1]
        exact cmp.not_ge ((Nat.cast_le.mpr e).trans (Nat.floor_le (mul_nonneg sp pos.le))))
      change (slope+δ)*r ≤ g
      linarith [show (k : ℝ) ≤ g by exact_mod_cast kg]
    · obtain ⟨l,u⟩ := old p hp (by omega)
      have sub := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) p)
      exact ⟨sub.trans l, fun g gt => by linarith [u g gt]⟩

/-- A lower bound per complete block suffices. The prefix observable
need only be nonnegative and obey the stated increments. -/
theorem sum_turns {i p N : ℕ} (pos : 0 < p) (f : ℕ → ℝ) (base : ∀ a, 0 ≤ f a)
    {r : ℝ} (rp : 0 ≤ r) (gain : ∀ a, i ≤ a → a+p ≤ N → f a + r*p ≤ f (a+p)) :
    r*N ≤ f N + r*((i : ℝ)+p) := by
  by_cases low : N < i+p
  · have cmp : (N : ℝ) ≤ (i : ℝ)+p := by exact_mod_cast low.le
    linarith [mul_le_mul_of_nonneg_left cmp rp,base N]
  -- Remove one full turn from the right so that the initial incomplete part stays
  -- fixed throughout the induction.
  have ih := sum_turns (N := N-p) (i := i) pos f base rp
    (fun a ha h => gain a ha (by omega))
  have g := gain (N-p) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at g
  rw [Nat.cast_sub (by omega)] at ih
  linarith
termination_by N
decreasing_by omega

/-- The suffix points all have the same sign as the first point. -/
theorem Repeating.negative {z : ℕ → ℤ} {s : ℕ → ℕ} {i p N B : ℕ}
    (r : Repeating z s i p N B) (start : ¬0 < z i) {a : ℕ}
    (ha : i ≤ a) (hn : a ≤ N) : z a < 0 := by
  obtain ⟨b,hb,lt,e⟩ := r.phase ha hn
  have turn := r.turn le_rfl r.room.le
  have sign := turn.sign (i := b-i) (by omega)
  have odd := turn.odd (Nat.zero_le p)
  simp only [fromTime,Nat.add_zero,Nat.add_sub_of_le hb] at sign odd
  rw [e]
  exact of_decide_eq_true (sign.symm.trans (decide_eq_true (by omega)))

end Collatz.Triples
