module

public import Triples.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact signed steps under a finite congruence (Sections 4 and 7)

Write z for the numerator with fixed denominator 805. Cancellation
of a gap costs exactly that many bits of precision. The signed
numerator cannot have zero image since 805 is prime to three.
The growth budget includes all removed powers of two.
-/

@[expose] public section
namespace Collatz.Triples

/-- A signed step at the actual gap of the observed path. -/
structure SignedStep (z w : ℤ) (g : ℕ) : Prop where
  odd : w % 2 = 1
  positive : 0 < g
  eq : 3*z+805 = 2^g*w

/-- Parity transfers at one bit of precision. -/
theorem Matches.odd {x H : ℕ} {z : ℤ} (h : Matches x z H) (p : 0 < H)
    (hx : x%2 = 1) : z%2 = 1 := by
  have e : 805*(x : ℤ)%2 = z%2 := h.lower (show 1 ≤ H by omega)
  omega

/-- One step multiplies the magnitude, including the removed factor,
by less than 2^10. -/
theorem signed_growth {z : ℤ} (odd : z%2 = 1) :
    0 < |3*z+805| ∧ |3*z+805| < 2^10*|z| := by
  rw [abs_pos,abs_lt]
  norm_num
  rcases le_total 0 z with pos | neg
  · rw [abs_of_nonneg pos]; omega
  · rw [abs_of_nonpos neg]; omega

/-- Congruence of the two undivided successors. -/
theorem Matches.raw {x y g H : ℕ} {z : ℤ} (h : Matches x z H)
    (step : 3*x+1 = 2^g*y) :
    2^g*(805*(y : ℤ)) ≡ 3*z+805 [ZMOD 2^H] := by
  have e : 3*(x : ℤ)+1 = 2^g*(y : ℤ) := by exact_mod_cast step
  have f : (2 : ℤ)^g*(805*(y : ℤ)) = 3*(805*x)+805 := by linarith
  rw [f]
  exact ((Int.ModEq.mul_left 3 h).add_right _)

/-- A sufficiently precise observation forces the exact signed gap.
If the gap used all the precision, the nonzero numerator would be
divisible by a power of two greater than its magnitude. -/
theorem Matches.advance {x y g H : ℕ} {z : ℤ} (h : Matches x z H)
    (odd : y%2 = 1) (pos : 0 < g) (step : 3*x+1 = 2^g*y)
    (room : |3*z+805| < 2^H) :
    g < H ∧ ∃ w, SignedStep z w g ∧ Matches y w (H-g) := by
  have eq := h.raw step
  have lt : g < H := by
    by_contra! le
    have d := eq.dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow _ le) _)
    have zero := signed_unique (Int.modEq_zero_iff_dvd.mpr d)
      (by rw [zero_sub,abs_neg]; exact room)
    omega
  have div := (Int.ModEq.of_dvd (pow_dvd_pow _ lt.le) eq).dvd_iff.mp (dvd_mul_right _ _)
  obtain ⟨w,hw⟩ := div
  rw [hw] at eq
  have power : (2 : ℤ)^H = 2^g * 2^(H-g) := by rw [← pow_add,Nat.add_sub_of_le lt.le]
  rw [power] at eq
  have matchNext : Matches y w (H-g) := Int.ModEq.mul_left_cancel' (by positivity) eq
  exact ⟨lt,w,⟨matchNext.odd (by omega) odd,pos,hw⟩,matchNext⟩

/-- Telescope over any contiguous section of a signed path. -/
theorem signed_budget {z : ℕ → ℤ} {s : ℕ → ℕ} {A t : ℕ}
    (small : |z 0| ≤ 2^A) (odd : z 0%2 = 1)
    (steps : ∀ i < t, SignedStep (z i) (z (i+1)) (s (i+1)-s i))
    (mono : ∀ i < t, s i ≤ s (i+1)) :
    2^(s t-s 0)*|z t| ≤ 2^(A+10*t) ∧ z t%2 = 1 ∧ s t-s 0 ≤ A+10*t := by
  induction t with
  | zero => simpa using And.intro small odd
  | succ t ih =>
    obtain ⟨prev,par,_⟩ := ih (fun i h => steps i (by omega)) (fun i h => mono i (by omega))
    have step := steps t (Nat.lt_succ_self t)
    have mag := (signed_growth par).2
    rw [step.eq,abs_mul,abs_pow,abs_of_pos (by decide : (0 : ℤ) < 2)] at mag
    have exp : s (t+1)-s 0 ≤ s t-s 0 + (s (t+1)-s t) := by omega
    have bound : 2^(s (t+1)-s 0)*|z (t+1)| ≤ 2^(A+10*(t+1)) := calc
      _ ≤ 2^(s t-s 0 + (s (t+1)-s t))*|z (t+1)| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) exp) (abs_nonneg _)
      _ ≤ 2^10*(2^(s t-s 0)*|z t|) := by
        rw [pow_add,mul_assoc]
        exact (mul_le_mul_of_nonneg_left mag.le (by positivity)).trans (le_of_eq (by ring))
      _ ≤ 2^10*2^(A+10*t) := mul_le_mul_of_nonneg_left prev (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
    have one : 1 ≤ |z (t+1)| := by have h := step.odd; rw [le_abs]; omega
    refine ⟨bound,step.odd,?_⟩
    exact (pow_le_pow_iff_right₀ (by decide : (1 : ℤ) < 2)).mp
      ((le_mul_of_one_le_right (by positivity) one).trans bound)

end Collatz.Triples
