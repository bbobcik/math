module

public import Collatz.RareMenus
public import Collatz.UnitOrbit
import Mathlib.Tactic.Linarith

/-!
# Transferring counts between residue classes

Transport a high count from one low residue class to all unit
classes. Doubling incurs bounded extra time and permutes the lifts.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Quarter Real Finset Filter
open scoped Classical

/-- On uniform lifts the induced map is a permutation. -/
theorem lift_perm {l j x z : ℕ} (h : 2 ^ j * x ≡ z [MOD 3 ^ l]) (hz : z < 3 ^ l) (n : ℕ) :
    ∃ e : Equiv.Perm (ZMod (3 ^ n)), ∀ y, 2 ^ j * (x + 3 ^ l * y.val) ≡
      z + 3 ^ l * (e y).val [MOD 3 ^ (l + n)] := by
  let f (y : ZMod (3 ^ n)) : ZMod (3 ^ n) := ↑(2 ^ j * x / 3 ^ l + 2 ^ j * y.val)
  have rel (y : ZMod (3 ^ n)) :
      2 ^ j * (x + 3 ^ l * y.val) ≡ z + 3 ^ l * (f y).val [MOD 3 ^ (l + n)] := by
    have low : 2 ^ j * x % 3 ^ l = z := (show 2 ^ j * x % 3 ^ l = z % 3 ^ l from h).trans
        (Nat.mod_eq_of_lt hz)
    have t : 2 ^ j * x / 3 ^ l + 2 ^ j * y.val ≡ (f y).val [MOD 3 ^ n] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val (f y)).symm
    rw [pow_add]
    have a := (t.mul_left' (3 ^ l)).add_left z
    rw [Nat.mul_add, ← Nat.add_assoc, ← low, Nat.mod_add_div, low] at a
    rwa [mul_add, mul_left_comm (2 ^ j) (3 ^ l)]
  have inj : Function.Injective f := by
    intro a b eq
    have d := rel a
    rw [eq] at d
    have t := Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_left (l + n)).pow_right j) (d.trans (rel b).symm)
    rw [pow_add] at t
    have r := Nat.ModEq.mul_left_cancel' (pow_ne_zero l (by decide : (3 : ℕ) ≠ 0))
      (Nat.ModEq.add_left_cancel' x t)
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr r
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), rel⟩

/-- Spend j ticks doubling before running any admissible list. -/
theorem delay (j k m x : ℕ) : gaps k m (2 ^ j * x) ≤ gaps (k + j) m x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ 2, mul_assoc]
    apply (ih (2 * x)).trans
    cases m with
    | zero => simp [gaps]
    | succ m =>
      rw [← Nat.add_assoc]
      conv_rhs => rw [gaps]
      omega

/-- Fraction of the lifts with fewer than D lists of m gaps at budget k. -/
def poor (m k l n x : ℕ) (D : ℝ) :=
  (∑ y : ZMod (3 ^ n), if (gaps k m (x + 3 ^ l * y.val) : ℝ) < D then (1 : ℝ) else 0) / (3 : ℝ) ^ n

/-- Extra leading doubles transfer a bound on poor lifts from one unit class to another. -/
theorem transport {m k l n x z : ℕ} (hl : 0 < l) (length : l + n = m + 1)
    (hx : x % 3 ≠ 0) (hz : z % 3 ≠ 0) (small : z < 3 ^ l) (D : ℝ) :
    poor m (k + 2 * 3 ^ l) l n x D ≤ poor m k l n z D := by
  obtain ⟨j, hj, h⟩ := reach_unit l x z hx hz
  obtain ⟨e, rel⟩ := lift_perm (h.of_dvd (pow_dvd_pow _ (Nat.le_succ l))) small n
  unfold poor
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Equiv.sum_comp e (fun y => if (gaps k m (z + 3 ^ l * y.val) : ℝ) < D then (1 : ℝ) else 0)]
  apply sum_le_sum
  intro y _
  have unit : (x + 3 ^ l * y.val) % 3 ≠ 0 := by
    have d : 3 ∣ 3 ^ l * y.val := dvd_mul_of_dvd_left (dvd_pow_self _ hl.ne') _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd d, Nat.add_zero, Nat.mod_mod]
    exact hx
  have a := rel y
  rw [length] at a
  -- The initial doublings change the root without consuming any of the required gaps.
  have le := (delay j k m (x + 3 ^ l * y.val)).trans
    (budgetMono (Nat.add_le_add_left hj.le k) m _ unit)
  rw [gaps_congr a] at le
  have cmp := Nat.cast_le (α := ℝ) |>.mpr le
  split_ifs <;> linarith

/-- All low unit classes at the same precision now satisfy the estimate. -/
theorem abundantAt (S : MenuScale) {ρ ε : ℝ} (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, x % 3 ≠ 0 →
      poor (n + l) (S.clock ρ (n + l) + 2 * 3 ^ l) l (1 + n) x (S.threshold ρ (n + l)) < ε := by
  filter_upwards [S.abundant_lifts hr he, eventually_gt_atTop 0] with l h hl
  filter_upwards [h] with n ok x hx
  obtain ⟨z, small, hz, cap⟩ := ok
  exact lt_of_le_of_lt (transport hl (by omega) hx hz small _) cap

/-- All low unit classes at the same precision now satisfy the estimate. -/
theorem abundant {ρ ε : ℝ} (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, x % 3 ≠ 0 →
      poor (n + l) (clock ρ (n + l) + 2 * 3 ^ l) l (1 + n) x (threshold ρ (n + l)) < ε :=
  abundantAt scale hr he

end Collatz.InverseTree
