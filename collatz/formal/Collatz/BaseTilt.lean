module

public import Collatz.GeometricWords

/-! Independent geometric gap laws parameterized by a positive tilt.
An index i represents i even steps followed by one odd tick. This
parameterization permits all success probabilities strictly between zero and one. -/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- A positive tilt with no upper restriction. -/
structure BaseTilt where
  w : ℝ
  pos : 0 < w

namespace BaseTilt
variable (D : BaseTilt)

/-- The probability that a gap finishes on its next tick. -/
def p : ℝ := D.w/(3+D.w)
/-- The surprise charged per tick. -/
def t : ℝ := Real.log (1+D.w/3)
/-- The probability of i even steps before the finishing odd tick. -/
def gap (i : ℕ) : ℝ := D.p*(1-D.p)^i
/-- Independent gaps multiply their probabilities. -/
def law (u : List ℕ) : ℝ := (u.map D.gap).prod

/-- Every gap can finish with positive probability. -/
theorem p_pos : 0 < D.p := by unfold p; have := D.pos; positivity
/-- The complementary probability is also positive. -/
theorem p_lt : D.p < 1 := by
  unfold p
  rw [div_lt_one (by have := D.pos; positivity)]
  linarith
/-- The cost per tick is strictly positive. -/
theorem t_pos : 0 < D.t := by
  unfold t
  apply log_pos
  have := D.pos
  linarith
/-- The geometric series normalizes the one-gap probabilities. -/
theorem gap_sum : HasSum D.gap 1 := by
  have hp := D.p_pos
  have hq : 0 ≤ 1-D.p := by linarith [D.p_lt]
  have t := (hasSum_geometric_of_lt_one hq (by linarith)).mul_left D.p
  have e : D.p * (1-(1-D.p))⁻¹ = 1 := by simp [ne_of_gt hp]
  rw [e] at t
  exact t

/-- The geometric expected tick count is the reciprocal of p. -/
theorem gap_mean : HasSum (fun i => D.gap i * ((i:ℝ)+1)) D.p⁻¹ := by
  have hp := D.p_pos
  have hq : 0 ≤ 1-D.p := by linarith [D.p_lt]
  have t := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs,abs_of_nonneg hq]; linarith : ‖(1-D.p:ℝ)‖ < 1)).mul_left D.p
  have hsum := t.add D.gap_sum
  have eq : D.p * ((1-D.p) / (1-(1-D.p))^2) + 1 = D.p⁻¹ := by
    rw [show 1-(1-D.p) = D.p by ring]
    field_simp [ne_of_gt hp]
    ring
  rw [eq] at hsum
  apply hsum.congr_fun
  intro i
  unfold gap
  ring

/-- Every finite word has positive probability. -/
theorem positive (u : List ℕ) : 0 < D.law u :=
  ProductGaps.positive D.gap (by intro i; unfold gap; have := D.p_pos; have := D.p_lt; positivity) u

/-- Independence splits the probability at any word boundary. -/
theorem append (u v : List ℕ) : D.law (u++v) = D.law u * D.law v :=
  ProductGaps.append D.gap u v

/-- The one-letter probability is the gap probability. -/
theorem one (i : ℕ) : D.law [i] = D.gap i := ProductGaps.one D.gap i

/-- The law is stationary and has a finite mean. -/
theorem member : D.law ∈ domain :=
  ⟨D.p⁻¹, ProductGaps.bounded D.gap (by intro i; unfold gap; have := D.p_pos; have := D.p_lt; positivity)
    D.gap_sum D.gap_mean⟩

/-- Multiplying the mean tick count by the success probability gives one. -/
theorem mean_p : mean D.law * D.p = 1 := by
  have e : mean D.law = D.p⁻¹ := by
    apply (moment_sum D.member).unique
    exact D.gap_mean.congr_fun (fun i => by rw [moment,D.one])
  rw [e, inv_mul_cancel₀ (ne_of_gt D.p_pos)]

/-- The two log identities express the geometric mass using tick cost. -/
theorem log_gap (i : ℕ) : -log (D.gap i) =
    (log 3 - log D.w) + ((i:ℝ)+1)*D.t := by
  have hw := D.pos
  have hp := D.p_pos
  have hq : 0 < 1-D.p := by linarith [D.p_lt]
  have hd : 0 < 3+D.w := by positivity
  have he : 1-D.p = 3/(3+D.w) := by unfold p; field_simp; ring
  have ht : 1+D.w/3 = (3+D.w)/3 := by ring
  unfold gap t
  rw [log_mul (ne_of_gt hp) (by positivity),log_pow,he,ht,
    log_div (by norm_num) (ne_of_gt hd),
    log_div (ne_of_gt hd) (by norm_num)]
  unfold p
  rw [log_div (ne_of_gt hw) (ne_of_gt hd)]
  ring

/-- The surprise of a word is affine in the number of gaps and ticks. -/
theorem surprise (m : ℕ) (u : Word m) :
    -log (D.law (Word.list m u)) = m*(log 3-log D.w) + Word.ticks m u * D.t := by
  induction m with
  | zero => simp [Word.list,Word.ticks,law]
  | succ m ih =>
    change -log (D.gap u.1 * D.law (Word.list m u.2)) = _
    rw [log_mul (by unfold gap; have := D.p_pos; have := D.p_lt; positivity) (D.positive _).ne',
      Word.ticks,Nat.cast_succ]
    linarith [D.log_gap u.1, ih u.2]

/-- The tilted product law supplies the standard geometric-source interface. -/
def source : GeometricSource :=
  ⟨D.law,D.member,D.positive,D.append,log 3-log D.w,D.t,D.surprise⟩

end BaseTilt
end StationaryWords
