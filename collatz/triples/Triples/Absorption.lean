module

public import Triples.Regroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absorbing the cost of long lifetimes (Section 5)

The number of occurrences is R. Final widths of at most two cost
at most 4R. The rest are disjoint at the final row, so their sum
is bounded by the strip width W. We prove the resulting inequality
with an arbitrarily small coefficient on W^(1+β). The coefficient
on the boundary loss must stay independent of this choice.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples

/-- A chain of length zero contributes no mass. All longer chains contribute a
nonnegative power of their length. -/
theorem mass_nonneg (β : ℝ) (n : ℕ) : 0 ≤ mass β n := by
  unfold mass
  positivity

/-- The sum over lifetimes can be dropped from the larger side of a bound without any
assumption on the number of chains. -/
theorem totalMass_nonneg (β : ℝ) (f : Lifetime → ℕ) (as : List Lifetime) :
    0 ≤ totalMass β f as := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
  exact mass_nonneg _ _

/-- Only lifetimes ending with more than two bits can require a
boundary allowance. Completed chains have already shrunk to one or two. -/
def residual (a : Lifetime) : ℕ := if 2 < a.g then a.g else 0

/-- Compare each retained width to W before taking its β-power. -/
theorem final_mass {β : ℝ} (hb : 0 < β) (hb1 : β ≤ 1) (W : ℕ) (as : List Lifetime)
    (live : ∀ a ∈ as, 0 < a.n) (fit : (as.map residual).sum ≤ W) :
    totalMass β Lifetime.g as ≤ 4 * ((as.map Lifetime.runs).flatten.length : ℝ) + mass β W := by
  have cmp : totalMass β Lifetime.g as ≤
      4 * ((as.map Lifetime.runs).flatten.length : ℝ) +
      (W : ℝ)^β * ((as.map residual).sum : ℝ) := by
    induction as with
    | nil => simp [totalMass]
    | cons a rest ih =>
      rw [List.map_cons, List.sum_cons] at fit
      have tail := ih (fun s hs => live s (by simp [hs])) (by omega)
      have point : mass β a.g ≤ 4 * (a.n : ℝ) + (W : ℝ)^β * residual a := by
        unfold mass residual
        split
        · rename_i h
          have cmp : (a.g : ℝ) ≤ W := by
            simp [residual, h] at fit
            exact_mod_cast (show a.g ≤ W by omega)
          exact (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg _) cmp hb.le) (Nat.cast_nonneg _)).trans
            (le_add_of_nonneg_left (by positivity))
        · rename_i h
          have small : (a.g : ℝ) ≤ 2 := by exact_mod_cast (show a.g ≤ 2 by omega)
          have v : (a.g : ℝ)^β ≤ 2 := (Real.rpow_le_rpow (Nat.cast_nonneg _) small hb.le).trans
            (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb1)
          have big : (1 : ℝ) ≤ a.n := by exact_mod_cast (show 1 ≤ a.n from live a (by simp))
          push_cast
          linarith [mul_le_mul v small (Nat.cast_nonneg _) (by norm_num)]
      have len : a.runs.length = a.n := List.length_ofFn
      simp only [totalMass, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
        len, Nat.cast_add] at tail ⊢
      linarith
  exact cmp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast fit) (by positivity : 0 ≤ (W : ℝ)^β)))

/-- The arithmetic parameters are fixed before the Diophantine
threshold. They may depend on the desired error η. -/
private theorem choose_loss {β η : ℝ} (hb : 0 < β) (hb1 : β < 1) (hη : 0 < η) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      3 * (δ^(1-β) + ε/β) ≤ (1-β)/8 * min 1 η := by
  let c := (1-β)/8 * min 1 η / 6
  have cp : 0 < c := by unfold c; have := sub_pos.mpr hb1; positivity
  refine ⟨c * β, c^((1-β)⁻¹), by positivity, by positivity, ?_⟩
  rw [Real.rpow_inv_rpow cp.le (sub_pos.mpr hb1).ne', mul_div_cancel_right₀ _ hb.ne']
  unfold c
  linarith

/-- After absorption, the lifetime moment is bounded by the number of
occurrences plus the final-row loss and the unpaired-run loss. Only C
depends on η. This distinction permits the strip width to be fixed before
choosing the maximal run length. -/
theorem lifetime_bound {β η : ℝ} (hb : 0 < β) (hb1 : β < 1) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ → ℤ) (n W : ℕ) (rows : List (List Run)) (as : List Lifetime),
      Rows x n rows → rows.flatten.Perm (as.map Lifetime.runs).flatten →
      (∀ a ∈ as, 0 < a.n) → (as.map residual).sum ≤ W →
      totalMass β Lifetime.n as ≤ C * rows.flatten.length + η * mass β W +
        (8/(1-β)) * (rows.length * ((n : ℝ)^β / β)) := by
  obtain ⟨ε, δ, he, hd, small⟩ := choose_loss hb hb1 hη
  obtain ⟨H, inequality⟩ := regroup hb hb1 he hd
  have pos := sub_pos.mpr hb1
  let k := (1-β)/8
  have kp : 0 < k := by unfold k; positivity
  refine ⟨6 + H/k, by positivity, ?_⟩
  intro x n W rows as valid eq live fit
  have e := inequality x n rows as valid eq
  dsimp only at e
  have final := final_mass hb hb1.le W as live fit
  rw [← eq.length_eq] at final
  -- Keep the two masses separate. The coefficient available for absorbing the error
  -- is different for each of them.
  let A := totalMass β Lifetime.n as
  let B := totalMass β Lifetime.g as
  have cost : 3 * (δ^(1-β) + ε/β) * (A+B) ≤
      k * A + k * (4 * rows.flatten.length) + k * η * mass β W := by
    have low := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) η) kp.le
    have high := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) η) kp.le
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl final)
      (by positivity : 0 ≤ 3 * (δ^(1-β) + ε/β))).trans
    have c1 : 3 * (δ^(1-β) + ε/β) ≤ k := small.trans (by simpa using low)
    have c2 : 3 * (δ^(1-β) + ε/β) ≤ k * η := small.trans high
    linarith only [mul_le_mul_of_nonneg_right c1 (totalMass_nonneg β Lifetime.n as),
      mul_le_mul_of_nonneg_right c1 (by positivity : (0 : ℝ) ≤ 4 * rows.flatten.length),
      mul_le_mul_of_nonneg_right c2 (mass_nonneg β W)]
  apply le_of_mul_le_mul_left _ kp
  have inv : k * (8/(1-β)) = 1 := by unfold k; field_simp
  have cancel : k * (H/k) = H := by field_simp
  rw [mul_add, mul_add, ← mul_assoc k (8/(1-β)), inv, one_mul,
    ← mul_assoc k (6+H/k), mul_add k 6, cancel]
  unfold A B k at cost
  unfold k
  linarith only [e, cost]

end Collatz.Triples
