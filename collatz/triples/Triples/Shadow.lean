module

public import Triples.Diagram
import Mathlib.Tactic.Linarith

/-!
# Finite precision along a signed path (Sections 4 and 7)

At each step divide by the actual gap. This defines a candidate even
when precision is inadequate. The theorem below proves that all these
divisions are exact on the stated interval. The hypotheses do not
assume a bound on the individual gaps.
-/

@[expose] public section
namespace Collatz.Triples

/-- Follow the observed powers of two from an initial signed value. -/
def shadow (s : ℕ → ℕ) (z : ℤ) : ℕ → ℤ
  | 0 => z
  | i+1 => (3*shadow s z i+805)/2^(s (i+1)-s i)

/-- The powers already divided out count against the same budget as
the size of the numerator. This joint estimate prevents an extra
factor of the length when following many steps. -/
structure Tracks (x s : ℕ → ℕ) (z : ℤ) (A H i : ℕ) : Prop where
  matchAt : Matches (x i) (shadow s z i) (H-s i)
  growth : 2^(s i)*|shadow s z i| ≤ 2^(A+10*i)
  spent : s i ≤ A+10*i
  exactSteps : ∀ j < i, SignedStep (shadow s z j) (shadow s z (j+1)) (s (j+1)-s j)

/-- Track an entire block from one sufficiently precise initial match. -/
theorem Diagram.track {x s : ℕ → ℕ} {T A H : ℕ} {z : ℤ}
    (p : Diagram x s T) (start : s 0 = 0)
    (small : |z| ≤ 2^A) (initial : Matches (x 0) z H)
    (t : ℕ) (time : t ≤ T) (precise : A+10*t < H) : Tracks x s z A H t := by
  induction t with
  | zero =>
    exact ⟨by simpa [start,shadow] using initial,by simpa [start,shadow] using small,
      by omega,by simp⟩
  | succ t ih =>
    have prev := ih (by omega) (by omega)
    have spent := prev.spent
    have parity := prev.matchAt.odd (by omega) (p.odd t (by omega))
    have room : |3*shadow s z t+805| < 2^(H-s t) := by
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2 : ℤ)^(s t))
      calc
        _ < 2^(s t)*(2^10*|shadow s z t|) :=
          mul_lt_mul_of_pos_left (signed_growth parity).2 (by positivity)
        _ = 2^10*(2^(s t)*|shadow s z t|) := by ring
        _ ≤ 2^10*2^(A+10*t) := mul_le_mul_of_nonneg_left prev.growth (by positivity)
        _ ≤ _ := by
          rw [← pow_add,← pow_add]
          exact pow_le_pow_right₀ (by decide) (by omega)
    have rise := p.rise t time
    obtain ⟨_,w,step,next⟩ := prev.matchAt.advance (p.odd _ time)
      (by omega) (p.gap t time) room
    have e : shadow s z (t+1) = w := by
      rw [shadow,step.eq,mul_comm,Int.mul_ediv_cancel _ (by positivity)]
    have steps : ∀ j < t+1,
        SignedStep (shadow s z j) (shadow s z (j+1)) (s (j+1)-s j) := by
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
      · rwa [e]
      · exact prev.exactSteps j lt
    have odd := initial.odd (by omega) (p.odd 0 (by omega))
    obtain ⟨growth,_,cost⟩ := signed_budget (z := shadow s z) small odd steps
      (fun i hi => (p.rise i (by omega)).le)
    rw [start,Nat.sub_zero] at growth cost
    rw [show H-s t-(s (t+1)-s t) = H-s (t+1) by omega] at next
    exact ⟨by rwa [e],growth,cost,steps⟩

end Collatz.Triples
