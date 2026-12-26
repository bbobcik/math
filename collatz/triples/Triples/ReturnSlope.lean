module

public import Triples.Closed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Division counts on a return (Appendix A)

For either sign in the large range the absolute multiplier exceeds
2999/1000 before division. Its twelfth power exceeds 2^19. Positive
returns of any size obey the sharper strict comparison with 3.
-/

@[expose] public section
namespace Collatz.Triples.SignedReturn
open Grid
variable {z : ℕ → ℤ} {s : ℕ → ℕ} {n : ℕ}

/-- Along a return the cumulative gap never decreases, so consecutive differences
telescope as natural numbers. -/
theorem mono (h : SignedReturn z s n) {i : ℕ} (hi : i < n) :
    s i ≤ s (i+1) := by have := (h.step i hi).positive; omega

/-- Multiply the step inequalities around the return. The endpoint magnitudes cancel,
leaving a lower bound of nineteen halvings per twelve steps on average. -/
theorem large_slope (h : SignedReturn z s n) {d : Grid} (first : d.Fits (z 0))
    (large : ∀ i < n, 2^(d.depth+1) ≤ d.mag (z i)) :
    19*n ≤ 12*(s n-s 0) := by
  have grow : ∀ i < n, 2^19*|z i|^12 ≤ ((2 : ℤ)^(s (i+1)-s i)*|z (i+1)|)^12 := by
    intro i hi
    have low : 805000 ≤ d.cofactor * 2^(d.depth+1) := by cases d <;> decide
    have bound := low.trans (Nat.mul_le_mul_left d.cofactor (large i hi))
    rw [show d.cofactor*d.mag (z i) = (z i).natAbs from
      Nat.mul_div_cancel' (h.fits first hi.le).dvd] at bound
    have e := congrArg abs (h.step i hi).eq
    rw [abs_mul,abs_of_pos (by positivity : (0 : ℤ) < 2^(s (i+1)-s i))] at e
    have mul : 2999*|z i| ≤ 1000*((2 : ℤ)^(s (i+1)-s i)*|z (i+1)|) := by
      rw [← e]
      simp only [abs_eq_max_neg]; omega
    have p := pow_le_pow_left₀ (by positivity) mul 12
    rw [mul_pow,mul_pow (1000 : ℤ)] at p
    apply le_of_mul_le_mul_left _ (by decide : (0 : ℤ) < 1000^12)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by decide : (1000 : ℤ)^12*2^19 ≤ 2999^12)
      (by positivity)).trans p
  -- Multiply the estimates without dividing by the intermediate magnitudes. Only the
  -- initial and current magnitudes remain in the induction invariant.
  have total : ∀ i ≤ n, (2 : ℤ)^(19*i)*|z 0|^12 ≤ 2^(12*(s i-s 0))*|z i|^12 ∧ s 0 ≤ s i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨le,start⟩ := ih (by omega)
      have := h.mono hi
      have g := grow i hi
      rw [mul_pow,← pow_mul,Nat.mul_comm _ 12] at g
      refine ⟨?_,by omega⟩
      rw [Nat.mul_succ,pow_add,mul_right_comm,
        show s (i+1)-s 0 = (s i-s 0)+(s (i+1)-s i) by omega,Nat.mul_add,pow_add,mul_assoc (2^(12*(s i-s 0)) : ℤ)]
      exact (mul_le_mul_of_nonneg_right le (by decide : (0 : ℤ) ≤ 2^19)).trans (by
        rw [mul_assoc,mul_comm (|z i|^12)]
        exact mul_le_mul_of_nonneg_left g (by positivity))
  -- Closure leaves the same absolute value at both ends. Oddness makes cancellation
  -- legitimate even for a negative return.
  have final := (total n le_rfl).1
  rw [h.eq] at final
  have p : 0 < |z 0| := by have := h.odd (Nat.zero_le n); exact abs_pos.mpr (by omega)
  exact (pow_le_pow_iff_right₀ (by decide : (1 : ℤ) < 2)).mp
    (le_of_mul_le_mul_right final (by positivity))

/-- Positive trajectories gain strictly more than a factor of three
per undivided step. The initial magnitude cancels on return. -/
theorem positive_slope (h : SignedReturn z s n) (pos : 0 < z 0) :
    (3 : ℤ)^n < 2^(s n-s 0) := by
  have total : ∀ i ≤ n, (3 : ℤ)^i*z 0 + 805*i ≤ 2^(s i-s 0)*z i ∧ s 0 ≤ s i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨le,start⟩ := ih (by omega)
      have := h.mono hi
      refine ⟨?_,by omega⟩
      rw [show s (i+1)-s 0 = (s i-s 0)+(s (i+1)-s i) by omega,
        pow_add (2 : ℤ),mul_assoc,← (h.step i hi).eq,pow_succ]
      push_cast
      linarith [one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := s i-s 0)]
  have final := (total n le_rfl).1
  rw [h.eq] at final
  apply lt_of_mul_lt_mul_right _ pos.le
  linarith [h.pos]

end Collatz.Triples.SignedReturn
