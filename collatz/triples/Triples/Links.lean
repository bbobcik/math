module

public import Triples.RunGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Linking equal-bit runs under multiplication by three (Section 5)

The integer parts x and y of two consecutive pure products satisfy
y = 3x + t with t equal to 0, 1 or 2. At every higher cut the same
three choices suffice. We encode a maximal run by keeping the bit
immediately below it. A run of zeros with a preceding one gives the
remainder 1. A run of ones with a preceding zero gives −2 when the
coefficient above it is rounded up. This convention handles the two
signs without a special case for a carry into the leading digit.
-/

@[expose] public section
namespace Collatz.Triples

/-- All possible integer parts after tripling a real number with integer part x. -/
def TripleStep (x y : ℤ) : Prop := 3*x ≤ y ∧ y < 3*x+3

/-- Cutting away arbitrary low bits does not enlarge the carry alphabet. -/
theorem TripleStep.cut {x y : ℤ} (s : TripleStep x y) (i : ℕ) :
    TripleStep (upper x i) (upper y i) := by
  have pos : (0 : ℤ) < 2 ^ i := by positivity
  have e := (Int.ediv_eq_iff_of_pos pos (x := x) (y := upper x i)).mp rfl
  unfold TripleStep at *
  unfold upper
  rw [Int.le_ediv_iff_mul_le pos, Int.ediv_lt_iff_lt_mul pos]
  unfold upper at e
  constructor <;> linarith

/-- The lower mark is at b+1, the upper mark at b+1+g. The offset b
therefore points at the bit just below the run. -/
structure LinkedRun (x : ℤ) (b g : ℕ) (A : ℤ) : Prop where
  length : 0 < g
  odd : A % 2 = 1
  digits : upper x b = 2^(g+1)*A + 1 ∨ upper x b = 2^(g+1)*A - 2

/-- A length of three or more leaves at least one bit after the next
step. The lower mark advances either one or two positions, while the
upper cut is unchanged and the rounded coefficient triples exactly. -/
theorem LinkedRun.advance {x y A : ℤ} {b g : ℕ} (r : LinkedRun x b g A)
    (s : TripleStep x y) (long : 3 ≤ g) :
    ∃ j : ℕ, (j = 1 ∨ j = 2) ∧ LinkedRun y (b+j) (g-j) (3*A) := by
  have carry := s.cut b
  unfold TripleStep at carry
  have odd := r.odd
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le long
  subst g
  have eq : (2 : ℤ)^(3+k+1)*A = 16*(2^k*A) := by rw [pow_succ, pow_add]; ring
  have e := r.digits
  rw [eq] at e
  -- Dividing the signed remainder by two gives 1 or −2 in the first
  -- case. Otherwise dividing by four does so.
  by_cases near : upper y b / 2 = 24 * (2^k*A) + 1 ∨
      upper y b / 2 = 24 * (2^k*A) - 2
  · refine ⟨1, Or.inl rfl, by omega, by omega, ?_⟩
    rw [upper_add, show 3+k-1+1 = 3+k by omega, pow_add, pow_one]
    rw [show (2 : ℤ)^3 * 2^k * (3*A) = 24 * (2^k*A) by ring]
    exact near
  · refine ⟨2, Or.inr rfl, by omega, by omega, ?_⟩
    rw [upper_add, show 3+k-2+1 = 2+k by omega, pow_add]
    rw [show (2 : ℤ)^2 * 2^k * (3*A) = 12 * (2^k*A) by ring]
    norm_num
    omega

/-- Recover both adjacent digits at the upper mark by retaining just
one bit of the run with the full coefficient above it. -/
theorem LinkedRun.top {x A : ℤ} {b g : ℕ} (r : LinkedRun x b g A) :
    Mark x (b+1+g) ∧ rounded x (b+1+g) = A := by
  have pos := r.length
  have odd := r.odd
  have low : upper x (b+g) = 2*A ∨ upper x (b+g) = 2*A-1 := by
    rw [upper_add]
    have p : (2 : ℤ) ≤ 2^g := by
      exact le_self_pow₀ (by decide) (by omega)
    rw [Int.ediv_eq_iff_of_pos (by omega), Int.ediv_eq_iff_of_pos (by omega)]
    rcases r.digits with e | e
    · left; rw [e, pow_succ]; constructor <;> linarith
    · right; rw [e, pow_succ]; constructor <;> linarith
  unfold Mark rounded
  rw [show b+1+g-1 = b+g by omega, show b+1+g = b+g+1 by omega,
    upper_add x (b+g) 1, pow_one]
  omega

/-- Recover the lower change and the equal-bit remainder used in the gap
identity. The sign of the remainder specifies the rounding bit. -/
theorem LinkedRun.bottom {x A : ℤ} {b g : ℕ} (r : LinkedRun x b g A) :
    Mark x (b+1) ∧ ConstantRun x (b+1) g := by
  have length := r.length
  have p : (2 : ℤ) ≤ 2^g := le_self_pow₀ (by decide) (by omega)
  have odd := r.odd
  have top := r.top.2
  unfold rounded at top
  rw [upper_add x (b+1) g] at top
  have even : (2 : ℤ)^g * A % 2 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero length.ne'
    rw [hk, pow_succ, mul_right_comm]
    omega
  unfold Mark ConstantRun
  rw [show b+1-1 = b by omega]
  rcases r.digits with e | e
  · have eq : upper x (b+1) = 2^g * A := by
      rw [upper_add, pow_one, e, pow_succ, mul_right_comm]
      omega
    rw [eq, Int.mul_emod_right]
    rw [eq, Int.mul_ediv_cancel_left A (by omega)] at top
    have low : upper x b % 2 = 1 := by rw [e, pow_succ, mul_right_comm]; omega
    rw [low, even, show upper x (b+1+g-1) % 2 = 0 by omega, mul_zero]
    omega
  · have eq : upper x (b+1) = 2^g * A - 1 := by
      rw [upper_add, pow_one, e, pow_succ, mul_right_comm]
      omega
    have both : upper x (b+1) / 2^g = A - 1 ∧ upper x (b+1) % 2^g = 2^g - 1 := by
      rw [Int.ediv_emod_unique (by omega)]
      exact ⟨by rw [eq]; ring, by omega, by omega⟩
    rw [both.1] at top
    have low : upper x b % 2 = 0 := by rw [e, pow_succ, mul_right_comm]; omega
    rw [low, both.2, show upper x (b+1+g-1) % 2 = 1 by omega, mul_one]
    omega

/-- An age counts consecutive incoming links at the same upper cut.
The first observed row may start a chain of age zero at any mark. -/
inductive Age (x : ℕ → ℤ) (c : ℕ) : ℕ → ℕ → Prop where
  | start {t : ℕ} (m : Mark (x t) c) : Age x c t 0
  | link {t j b g : ℕ} {A : ℤ} (prev : Age x c t j)
      (cut : b+1+g = c) (run : LinkedRun (x t) b g A)
      (long : 3 ≤ g) (step : TripleStep (x t) (x (t+1))) :
      Age x c (t+1) (j+1)

/-- The divisibility used in the interval argument holds along the
entire chain, independently of any choices of incoming links. -/
theorem Age.divides {x : ℕ → ℤ} {c t j : ℕ} (age : Age x c t j) :
    Mark (x t) c ∧ (3 : ℤ)^j ∣ rounded (x t) c := by
  induction age with
  | start m => exact ⟨m, by simp⟩
  | @link t j b g A prev cut run long step ih =>
    obtain ⟨i, hi, next⟩ := run.advance step long
    have top := next.top
    rw [show b+i+1+(g-i) = c by omega] at top
    have old := run.top.2
    rw [cut] at old
    refine ⟨top.1, ?_⟩
    rw [top.2, pow_succ', ← old]
    exact mul_dvd_mul_left _ ih.2

end Collatz.Triples
