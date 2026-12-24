module

public import Collatz.GapFamilies
public import Collatz.UniformLifts
import Mathlib.Tactic.Linarith

/-!
# Legal words and the final digit of the root

Legal words at an integer root. One extra digit, supplied by a
one-gap continuation, certifies that the last node survives pruning.
The finite menu counts each prefix once regardless of the witness.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Quarter High GapBias Finset

/-- A word can be followed by at least one more gap. -/
def Allowed {m : ℕ} (z : ℕ) (u : Word m) :=
  ∃ v : Word 1, (z : ZMod (3 ^ (1 + m))) = digits (1 + m) (Word.join m 1 (u, v))

/-- Even the starting point of an allowed word must be a unit modulo three. -/
theorem allowed_unit {m z : ℕ} {u : Word m} (h : Allowed z u) : z % 3 ≠ 0 := by
  obtain ⟨v, hv⟩ := h
  have eq : z ≡ value (Word.join m 1 (u, v)) [MOD 3 ^ (1 + m)] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (hv.trans (ZMod.natCast_zmod_val _).symm)
  have red := eq.of_dvd (dvd_pow_self 3 (by omega : 1 + m ≠ 0))
  have unit : ∀ k : ℕ, 0 < k → ∀ w : Word k, value w % 3 ≠ 0 := by
    rintro (_ | k) hk w
    · omega
    exact unit_value w
  exact ne_of_eq_of_ne red (unit _ (by omega) _)

/-- Strip the first gap, keeping track of the next surviving unit. -/
theorem allowed_step {m : ℕ} (z g : ℕ) (u : Word m) :
    Allowed (m := m + 1) z (g, u) ↔
      ∃ y : ℕ, 2 ^ (g + 1) * z = 1 + 3 * y ∧ Allowed y u := by
  constructor
  · rintro ⟨v, h⟩
    let w := Word.join m 1 (u, v)
    let one : Word 1 := (g, ())
    have t := concat one w
    change 2 ^ (g + 1) * value (Word.join (m + 1) 1 ((g, u), v)) ≡
      1 + 3 * value w [MOD 3 ^ (1 + m + 1)] at t
    have e : z ≡ value (Word.join (m + 1) 1 ((g, u), v)) [MOD 3 ^ (1 + m + 1)] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (h.trans (ZMod.natCast_zmod_val _).symm)
    have a := (e.mul_left (2 ^ (g + 1))).trans t
    have b : 2 ^ (g + 1) * z % 3 = (1 + 3 * value w) % 3 :=
      a.of_dvd (dvd_pow_self 3 (by omega))
    let y := (2 ^ (g + 1) * z - 1) / 3
    have hy : 2 ^ (g + 1) * z = 1 + 3 * y := by unfold y; omega
    rw [hy, pow_succ'] at a
    have c := Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_left_cancel' 1 a)
    exact ⟨y, hy, v, ((ZMod.natCast_eq_natCast_iff ..).mpr c).trans (ZMod.natCast_zmod_val _)⟩
  rintro ⟨y, step, v, h⟩
  exact ⟨v, first_gap _ step h⟩

/-- Spend one leading double by moving it into the starting root. -/
theorem allowed_double {m : ℕ} (z g : ℕ) (u : Word m) :
    Allowed (m := m + 1) z (g + 1, u) ↔ Allowed (m := m + 1) (2 * z) (g, u) := by
  rw [allowed_step, allowed_step, pow_succ 2 (g + 1), mul_assoc]

/-- A zero gap takes the odd inverse branch immediately, provided that branch is legal. -/
theorem allowed_odd {m : ℕ} (z : ℕ) (u : Word m) :
    Allowed (m := m + 1) z (0, u) ↔ legal z ∧ Allowed (oddParent z) u := by
  rw [allowed_step]
  simp only [zero_add, pow_one, legal, oddParent]
  constructor
  · rintro ⟨y, h, ok⟩
    have := allowed_unit ok
    rw [show (2 * z - 1) / 3 = y by omega]
    exact ⟨⟨by omega, this⟩, ok⟩
  rintro ⟨⟨h, _⟩, ok⟩
  exact ⟨_, by omega, ok⟩

/-- At every unit the time-limited menu has exactly the recursive count. -/
theorem menu_exists (k m z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ s : Finset (Word m), s.card = gaps k m z ∧
      ∀ u, u ∈ s ↔ Word.ticks m u ≤ k ∧ Allowed z u := by
  classical
  have empty (k z : ℕ) (h : z % 3 ≠ 0) :
      ∃ s : Finset (Word 0), s.card = gaps k 0 z ∧
        ∀ u, u ∈ s ↔ Word.ticks 0 u ≤ k ∧ Allowed z u := by
    refine ⟨{()}, by rw [gaps]; rfl, ?_⟩
    rintro ⟨⟩
    have a : Allowed (m := 0) z () := by
      by_cases e : z % 3 = 1
      · refine ⟨(1, ()), (digits_spec _ _ _).mpr ?_⟩
        change 4 * z % 3 = 1 % 3
        omega
      refine ⟨(0, ()), (digits_spec _ _ _).mpr ?_⟩
      change 2 * z % 3 = 1 % 3
      omega
    exact iff_of_true (Finset.mem_singleton_self _) ⟨Nat.cast_nonneg _, a⟩
  induction k generalizing m z with
  | zero =>
    cases m with
    | zero => exact empty _ _ hz
    | succ m =>
      refine ⟨∅, by rw [gaps]; rfl, ?_⟩
      intro u
      simp only [notMem_empty, false_iff, Word.ticks, Nat.cast_zero]
      exact fun h => by linarith [h.1, Word.ticks_nonneg m u.2, Nat.cast_nonneg (α := ℝ) u.1]
  | succ k ih =>
    cases m with
    | zero => exact empty _ _ hz
    | succ m =>
      obtain ⟨s, cs, hs⟩ := ih (m + 1) (2 * z) (by omega)
      -- An illegal odd step contributes an empty family to the same recursion.
      have branch : ∃ r : Finset (Word m),
          r.card = (if legal z then gaps k m (oddParent z) else 0) ∧
          ∀ u, u ∈ r ↔ Word.ticks m u ≤ k ∧ legal z ∧ Allowed (oddParent z) u := by
        by_cases h : legal z
        · simpa [h] using ih m (oddParent z) h.2
        exact ⟨∅, by simp [h], by simp [h]⟩
      obtain ⟨r, cr, hr⟩ := branch
      let inc : Word (m + 1) ↪ Word (m + 1) :=
        ⟨fun u => (u.1 + 1, u.2), fun _ _ h =>
          Prod.ext (Nat.succ.inj (congrArg Prod.fst h)) (Prod.mk.inj h).2⟩
      let odd : Word m ↪ Word (m + 1) :=
        ⟨fun u => (0, u), fun _ _ h => congrArg Prod.snd h⟩
      -- The first gap index separates the doubled branch from an immediate odd step.
      have dis : Disjoint (s.map inc) (r.map odd) := by
        apply disjoint_left.mpr
        intro u hu hv
        obtain ⟨v, _, rfl⟩ := mem_map.mp hu
        obtain ⟨w, _, e⟩ := mem_map.mp hv
        exact Nat.succ_ne_zero v.1 (congrArg Prod.fst e.symm)
      refine ⟨s.map inc ∪ r.map odd, ?_, ?_⟩
      · rw [card_union_of_disjoint dis, card_map, card_map, cs, cr, gaps]
      have ie (x : Word (m + 1)) (g : ℕ) (w : Word m) : inc x = (g,
          w) ↔ x.1 + 1 = g ∧ x.2 = w := Prod.mk.injEq .. |>.to_iff
      have oe (x : Word m) (g : ℕ) (w : Word m) : odd x = (g,
          w) ↔ 0 = g ∧ x = w := Prod.mk.injEq .. |>.to_iff
      intro u
      rw [mem_union, mem_map, mem_map, Word.ticks]
      -- Recover the branch from the first index to prove the converse inclusion.
      obtain ⟨(_|g), w⟩ := u
      · rw [allowed_odd]
        simp [ie, oe, hr]; grind
      rw [allowed_double]
      simp [ie, oe, hs, Word.ticks]
      constructor
      · rintro ⟨⟨j, v⟩, ⟨ht, ha⟩, rfl, rfl⟩
        exact ⟨by linarith, ha⟩
      rintro ⟨ht, ha⟩
      exact ⟨(g, w), ⟨by dsimp; linarith, ha⟩, rfl, rfl⟩

end Collatz.InverseTree
