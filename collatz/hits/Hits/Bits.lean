module

public import Hits.Count
import Mathlib.Tactic.Ring

/-! # The two residues at the switch -/

@[expose] public section
namespace Collatz.Hits
open Triples

/-- A triple beginning at bit i occupies the top eighth of the
residue interval modulo 2^(i+3). -/
theorem top {x i : ℕ} (h : hit x i = true) : 7*2^i ≤ x % 2^(i+3) := by
  induction i generalizing x with
  | zero =>
    simp [hit, Nat.testBit_succ, Nat.testBit_zero] at h
    norm_num
    omega
  | succ i ih =>
    have e : hit (x/2) i = true := by
      simpa only [hit, Nat.testBit_succ, Nat.succ_add] using h
    have low := ih e
    rw [Nat.succ_add, pow_succ, pow_succ 2 (i+3), Nat.mul_comm (2^(i+3))]
    rw [← Nat.mod_mul_right_div_self] at low
    omega

/-- Below 2^K the residue of 1/3 cannot lie in the top eighth
at any shorter precision. The same argument applies to 1. -/
theorem clear {x K q : ℕ} (hq : q = 1 ∨ q = 3)
    (h : q*x ≡ 1 [MOD 2^K]) : indicator x K = 0 := by
  rw [miss_iff]
  intro i hi found
  let m := 2^(i+3)
  let r := x % m
  have large : 8 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ i+3)
  have low : 7*m ≤ 8*r := by
    have t := top found
    unfold r m
    rw [pow_add] at *
    norm_num at *
    omega
  have high : r < m := Nat.mod_lt _ (by omega)
  have hr : r ≡ x [MOD m] := Nat.mod_mod _ _
  have eq : q*r ≡ 1 [MOD m] :=
    (hr.mul_left q).trans (h.of_dvd (pow_dvd_pow _ hi))
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ q*r by rcases hq with rfl|rfl <;> omega)).mp eq.symm
  have lt : k < q := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    rw [← hk,Nat.mul_comm m q]
    rcases hq with rfl|rfl <;> omega
  have bound := Nat.mul_le_mul_left m (show k+1 ≤ q from lt)
  rw [Nat.mul_succ, ← hk] at bound
  rcases hq with rfl|rfl <;> omega

theorem forced {x y z K : ℕ} (wide : 3 ≤ K)
    (a : 3*x+1 = 2*y) (b : 3*y+1 = 2*z) (odd : z%2 = 1) :
    indicator x K = 1 := by
  have h : hit x 0 = true := by
    simp [hit,Nat.testBit_succ,Nat.testBit_zero]
    omega
  have ne : indicator x K ≠ 0 := fun e => (miss_iff x K).mp e 0 wide h
  unfold indicator at *
  split_ifs at * <;> simp_all

end Collatz.Hits
