module

public import Hits.Tail
import Mathlib.Tactic.Ring

/-! # Transport of the two tail estimates to the requested cut -/

@[expose] public section
namespace Collatz.Hits
open Triples
variable {x s : ℕ → ℕ} {N : ℕ}

private theorem sound (p : Path x N) (d : Diagram x s N)
    (k i g u v : ℕ) (hi : i ≤ N) (h : tailTest k (2^g*x i) u v = true) :
    tailOK (x N) (u*2^g*2^(s N-s i)) (v*3^(N-i)) = true := by
  induction k generalizing i g u v with
  | zero => simp [tailTest] at h
  | succ k ih =>
    rw [tailTest] at h
    cases g with
    | succ g =>
      rw [pow_succ',mul_assoc] at h
      simp only [Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      rw [pow_succ',← mul_assoc u, mul_comm u 2]
      exact ih i g (2*u) v hi h
    | zero =>
      have live := p.live i hi
      simp only [pow_zero,one_mul,d.odd i hi, Nat.one_ne_zero,ite_false,
        show x i ≠ 1 by omega,Bool.and_eq_true] at h
      rcases hi.eq_or_lt with rfl|lt
      · simpa using h.1
      have step := d.gap i lt
      have rise := d.rise i lt
      have mono := d.mono (i+1) N lt le_rfl
      obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show s (i+1)-s i ≠ 0 by omega)
      rw [step,e,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      have r := ih (i+1) j (2*u) (3*v) lt h.2
      rw [show N-i = N-(i+1)+1 by omega,pow_succ,
        show s N-s i = j+1+(s N-s (i+1)) by omega,pow_add,pow_succ]
      convert r using 2 <;> ring

theorem small_tail (cov : Covered 0 9000) (p : Path x N) (d : Diagram x s N)
    (i : ℕ) (hi : i ≤ N) (low : x i < 18000) :
    let a := x N*2^(s N-s i)
    let b := x i*3^(N-i)
    a*5 ≤ b*7 ∧ (x N ≤ 3077 ∨ a*10000 ≤ b*10045) := by
  have := p.live i hi
  have := d.odd i hi
  have t := cov ((x i-3)/2) (by omega) (by omega)
  rw [show 2*((x i-3)/2)+3 = x i by omega] at t
  have r := sound p d 400 i 0 1 (x i) hi (by simpa using t)
  simpa only [tailOK,pow_zero,one_mul,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using r

end Collatz.Hits
