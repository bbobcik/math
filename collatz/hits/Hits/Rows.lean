module

public import Hits.Fall
import Mathlib.Tactic.Ring

/-! # The rational rows of the sharp construction

Use denominator 135 throughout. The three cyclic numerators are
621, 999, 783. The optional insertion has numerators 253, 447, 369.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

def Row (x z K : ℕ) := 135*x ≡ z [MOD 2^K]

theorem back {x y z w g K : ℕ} (actual : 3*x+1 = 2^g*y)
    (ref : 3*z+135 = 2^g*w) (nextRow : Row y w K) : Row x z K := by
  apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow_left K)
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 135)
  rw [show 3*(135*x)+135 = 135*(3*x+1) by ring,actual,ref,mul_left_comm]
  exact Nat.ModEq.mul_left _ nextRow

theorem terminalRow {x K : ℕ} (last : Matches x 3703 K) : Row x 621 K := by
  have e : 805*x ≡ 3703 [MOD 2^K] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact last
  have t : 5*x ≡ 23 [MOD 2^K] := by
    apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 161 by decide).pow_left K)
    rw [← Nat.mul_assoc]
    exact e
  unfold Row
  simpa only [← Nat.mul_assoc] using t.mul_left 27

private def safe : List ℤ :=
  [621,243,54,27,-54,-27,-81,-108,999,432,216,108,447,156,78,39,-48,-24,-12,-6,-3,-69,-102,-51,-93,-114,-57,-96]

private theorem stable : ∀ a ∈ safe, strip 135 a ∈ safe ∧ a%8 ≠ (-135)%8 := by
  decide +kernel

theorem zero_iff (x K : ℕ) : indicator x K = 0 ↔ copies x K = 0 := by
  rw [miss_iff]
  induction K with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies,Nat.add_eq_zero_iff,← ih]
    by_cases h : 2 ≤ k
    · simp only [h,true_and,ite_eq_right_iff,Nat.one_ne_zero]
      constructor
      · intro all
        exact ⟨fun i hi => all i (by omega), all _ (by omega)⟩
      · rintro ⟨prev,last⟩ i hi
        by_cases e : i = k-2
        · exact e.symm ▸ last
        exact prev i (by omega)
    simp [h,show ∀ i, ¬i+3 ≤ k+1 from fun i => by omega,
      show ∀ i, ¬i+3 ≤ k from fun i => by omega]

theorem rowMiss {x z K : ℕ} (m : Row x z K) (hz : z = 621 ∨ z = 999 ∨ z = 447) :
    indicator x K = 0 := by
  have matchAt : (135:ℤ)*x ≡ z [ZMOD 2^K] := by
    have := Int.natCast_modEq_iff.mpr (show 135*x ≡ z [MOD 2^K] from m)
    push_cast at this
    exact this
  have a (i : ℕ) : tail 135 z i ∈ safe := by
    induction i with
    | zero => rcases hz with rfl|rfl|rfl <;> decide +kernel
    | succ i ih => exact (stable _ ih).1
  rw [zero_iff,score_eq (by decide : (135:ℤ)%2 = 1) matchAt]
  clear matchAt m
  induction K with
  | zero => rfl
  | succ k ih => rw [score,ih,ite_eq_right (fun h => (stable _ (a (k-2))).2 h.2)]

theorem rowHit {x z K : ℕ} (m : Row x z K) (wide : 11 ≤ K)
    (hz : z = 253 ∨ z = 369 ∨ z = 783) : indicator x K = 1 := by
  have lo : 135*x ≡ z [MOD 2^11] := Nat.ModEq.of_dvd (pow_dvd_pow _ wide) m
  have matchAt : (135:ℤ)*x ≡ z [ZMOD 2^11] := by
    have := Int.natCast_modEq_iff.mpr lo
    push_cast at this
    exact this
  have w := copies_mono x wide
  rw [score_eq (by decide : (135:ℤ)%2 = 1) matchAt] at w
  have pos : 0 < score 135 z 11 := by rcases hz with rfl|rfl|rfl <;> decide +kernel
  have ne := mt (zero_iff x K).mp (Nat.ne_of_gt (pos.trans_le w))
  unfold indicator at *
  split_ifs at * <;> simp_all

end Collatz.Hits
