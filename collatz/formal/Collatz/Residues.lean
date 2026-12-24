module

public import Collatz.InverseTree
public import Mathlib.Data.Nat.ModEq

/-!
# Precision lost at each inverse division

A division by three consumes one ternary digit. The final digit
is reserved for the pruning test. Doubling consumes no digits.
-/

@[expose] public section
namespace Collatz.InverseTree

/-- On admissible odd branches, congruence descends one level. -/
theorem parent_congr {x y n : ℕ} (h : x ≡ y [MOD 3 * n]) (hx : x % 3 = 2)
    (hy : y % 3 = 2) : oddParent x ≡ oddParent y [MOD n] := by
  apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
  have ex : 3 * oddParent x = 2 * x - 1 := by unfold oddParent; omega
  have ey : 3 * oddParent y = 2 * y - 1 := by unfold oddParent; omega
  rw [ex, ey]
  exact Nat.ModEq.sub (by omega) (by omega) (h.mul_left 2) (Nat.ModEq.refl 1)

/-- One extra trit beyond n significant trits lets us test legality
and retain n trits at the new parent. -/
theorem branch_congr {x y n : ℕ} (h : x ≡ y [MOD 3 ^ (n + 2)]) (hx : legal x) :
    legal y ∧ oddParent x ≡ oddParent y [MOD 3 ^ (n + 1)] := by
  rw [pow_succ', pow_succ'] at h
  have hy : y % 3 = 2 := Eq.trans (h.of_mul_right _).symm hx.1
  have p := parent_congr h hx.1 hy
  exact ⟨⟨hy, fun he => hx.2 (Eq.trans (p.of_mul_right _) he)⟩, by rwa [pow_succ']⟩

/-- Gap counts use precision m+1 even if the tick budget is much larger. -/
theorem gaps_congr {k m x y : ℕ} (h : x ≡ y [MOD 3 ^ (m + 1)]) :
    gaps k m x = gaps k m y := by
  induction k generalizing m x y with
  | zero => cases m <;> simp [gaps]
  | succ k ih =>
    cases m with
    | zero => simp [gaps]
    | succ m =>
      rw [gaps, gaps, ih (h.mul_left 2)]
      by_cases hx : legal x
      · obtain ⟨hy, p⟩ := branch_congr h hx
        rw [ite_eq_left hx, ite_eq_left hy, ih p]
      · have hy : ¬ legal y := fun a => hx (branch_congr h.symm a).1
        simp [hx, hy]

/-- At fixed depth k all terms need at most k+1 trits. -/
theorem leaves_congr {k x y : ℕ} (h : x ≡ y [MOD 3 ^ (k + 1)]) :
    leaves k x = leaves k y := by
  rw [depth, depth]
  apply Finset.sum_congr rfl
  intro m hm
  exact gaps_congr (h.of_dvd (pow_dvd_pow _ (Finset.mem_range.mp hm)))

/-- Any predicate of the count can be checked on the finite residue range.
The reverse implication works for arbitrary k, including depth zero. -/
theorem finite_test (k : ℕ) (P : ℕ → Prop) :
    (∀ z : ℕ, z % 3 ≠ 0 → P (leaves k z)) ↔
    (∀ z < 3 ^ (k + 1), z % 3 ≠ 0 → P (leaves k z)) := by
  refine ⟨fun h z _ => h z, ?_⟩
  intro f z hz
  have h : z ≡ z % 3 ^ (k + 1) [MOD 3 ^ (k + 1)] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod]
  rw [leaves_congr h]
  apply f _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [pow_succ'] at h ⊢
  exact fun he => hz (Eq.trans (h.of_mul_right _) he)

end Collatz.InverseTree
