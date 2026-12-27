module

public import Hits.Attach

/-! # The finite exclusion at the coefficient bound

The cut i is a last minimum of the weight. The test only uses the
sign of the weight there and positivity on the part after i. -/

@[expose] public section
namespace Collatz.Hits
open Triples
variable {x s : ℕ → ℕ} {N i r : ℕ} {w : List ℕ}

structure Violation (x s : ℕ → ℕ) (N i : ℕ) : Prop where
  d : Diagram x s N
  zero : s 0 = 0
  lo : 19 ≤ N
  hi : N ≤ 123
  budget : s N ≤ clock N
  bad : count x 49 N < target N
  low : weight x s i ≤ 0
  pos : Positive (weight x s) i N

theorem Violation.size (v : Violation x s N i)
    (bound : weight x s N-weight x s i+1 ≤ (r:ℤ)) : 72+3*N < 4*r := by
  have a := (region (by have := v.lo; omega : 0 < N)).2
  unfold rho at a
  have b := mul_lt_mul_of_pos_right slope_range.1 (by have := v.lo; positivity : 0 < (N:ℝ))
  have l : 19*N < 12*clock N + 12 := by
    exact_mod_cast (show 19*(N:ℝ) < 12*clock N+12 by linarith)
  have := split_clock (by have := v.lo; omega : 0 < N)
  have low := v.low
  have budget := v.budget
  have bad := v.bad
  unfold weight score at bound low
  omega

theorem Violation.test (v : Violation x s N i) (word : Word s i N w)
    (bound : weight x s N-weight x s i+1 ≤ (r:ℤ))
    {go : ℕ → ℕ → ℕ → Bool}
    (ok : checkLength N w.length w.sum r go = true) :
    ∃ e f, s i ≤ e+i ∧ count x 49 i ≤ f ∧ go i e f = true := by
  have lo := v.lo
  have len := word.len
  have sum := word.sum
  have counts : count x 49 i ≤ count x 49 N := by
    suffices ∀ j, i ≤ j → count x 49 i ≤ count x 49 j from this N (by omega)
    intro j h
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [count]; omega
  have cost := steps_le v.d i (by omega)
  have budget := v.budget
  have bad := v.bad
  have low := v.low
  have split := split_clock (by omega : 0 < N)
  have earlier := four v.d (by omega : 0 ≤ i) (by omega)
  unfold weight score at bound low
  unfold score at earlier
  rw [v.zero,count] at earlier
  unfold checkLength at ok
  rw [← clock_eq,show N-w.length = i by omega] at ok
  simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with a|ok
  · omega
  exact ⟨_,_,by omega,by omega,ok⟩

private theorem Violation.tested (v : Violation x s N i) (word : Word s i N w)
    (bound : weight x s N-weight x s i+1 ≤ (r:ℤ))
    {go : ℕ → ℕ → ℕ → Bool}
    (ok : (List.range (min 124 ((4*r-69)/3)-max 19 w.length)).all
      (fun a => checkLength (max 19 w.length+a) w.length w.sum r go) = true) :
    ∃ e f, s i ≤ e+i ∧ count x 49 i ≤ f ∧ go i e f = true := by
  have := v.size bound
  have len := word.len
  have lo := v.lo
  have hi := v.hi
  have t := List.all_eq_true.mp ok (N-max 19 w.length) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le (by omega : max 19 w.length ≤ N)] at t
  exact v.test word bound t

theorem Violation.refine (v : Violation x s N i) (word : Word s i N w)
    (h k : ℕ) (le : h+k ≤ 49)
    (ok : refinement w (x N%2^h) h k = true) : False := by
  induction k generalizing h with
  | zero =>
    have b := word.bound v.d le_rfl (r_gain x s) v.pos h
    have := v.size b
    rw [refinement] at ok
    dsimp only at ok
    rw [Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with bad|ok
    · omega
    obtain ⟨e,f,cost,hits,u⟩ := v.tested word b ok
    obtain ⟨l,a,o⟩ := word.origin v.d le_rfl h le
    rw [o] at u
    exact attach_reject v.d v.zero (by have := word.len; omega) l e f a cost hits u
  | succ k ih =>
    have b := word.bound v.d le_rfl (r_gain x s) v.pos h
    have := v.size b
    rw [refinement] at ok
    dsimp only at ok
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at ok
    rcases ok with (bad|done')|⟨l,r⟩
    · omega
    · obtain ⟨_,_,_,_,e⟩ := v.tested word b done'
      contradiction
    apply ih (h+1) (by omega)
    rcases lift_bits (x N) h with e|e <;> rw [e] <;> assumption

end Collatz.Hits
