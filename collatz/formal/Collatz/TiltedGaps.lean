module

public import Collatz.BaseTilt

/-! Independent geometric gap laws parameterized by a positive tilt.
An index i represents i even steps followed by one odd tick. The upper
bound on the tilt makes the per-gap discount strictly positive. -/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- A positive tilt below the range where the geometric discount vanishes. -/
structure Tilt where
  w : ℝ
  pos : 0 < w
  small : w < 3/2

namespace Tilt
variable (D : Tilt)

/-- Forget the upper bound when using general geometric-distribution results. -/
def base : BaseTilt := ⟨D.w,D.pos⟩

/-- The probability that a gap finishes on its next tick. -/
def p : ℝ := D.w/(3+D.w)
/-- The surprise charged per tick. -/
def t : ℝ := Real.log (1+D.w/3)
/-- The probability of i even steps before the finishing odd tick. -/
def gap (i : ℕ) : ℝ := D.p*(1-D.p)^i
/-- Independent gaps multiply their probabilities. -/
def law (u : List ℕ) : ℝ := (u.map D.gap).prod

/-- Every gap can finish with positive probability. -/
theorem p_pos : 0 < D.p :=
  D.base.p_pos

/-- The complementary probability is also positive. -/
theorem p_lt : D.p < 1 :=
  D.base.p_lt

/-- The cost per tick is strictly positive. -/
theorem t_pos : 0 < D.t :=
  D.base.t_pos

/-- The rate log w is strictly below the charge per tick. -/
theorem discount : Real.log D.w < D.t := by
  unfold t
  apply log_lt_log D.pos
  have := D.small
  linarith

/-- The geometric series normalizes the one-gap probabilities. -/
theorem gap_sum : HasSum D.gap 1 :=
  D.base.gap_sum

/-- The geometric expected tick count is the reciprocal of p. -/
theorem gap_mean : HasSum (fun i => D.gap i * ((i:ℝ)+1)) D.p⁻¹ :=
  D.base.gap_mean

/-- Every finite word has positive probability. -/
theorem positive (u : List ℕ) : 0 < D.law u :=
  D.base.positive u

/-- Independence splits the probability at any word boundary. -/
theorem append (u v : List ℕ) : D.law (u++v) = D.law u * D.law v :=
  D.base.append u v

/-- The one-letter probability is the gap probability. -/
theorem one (i : ℕ) : D.law [i] = D.gap i :=
  D.base.one i

/-- The law is stationary and has a finite mean. -/
theorem member : D.law ∈ domain :=
  D.base.member

/-- Multiplying the mean tick count by the success probability gives one. -/
theorem mean_p : mean D.law * D.p = 1 :=
  D.base.mean_p

/-- The two log identities express the geometric mass using tick cost. -/
theorem log_gap (i : ℕ) : -log (D.gap i) =
    (log 3 - log D.w) + ((i:ℝ)+1)*D.t :=
  D.base.log_gap i

/-- The surprise of a word is affine in the number of gaps and ticks. -/
theorem surprise (m : ℕ) (u : Word m) :
    -log (D.law (Word.list m u)) = m*(log 3-log D.w) + Word.ticks m u * D.t :=
  D.base.surprise m u

/-- The tilted product law supplies the standard geometric-source interface. -/
def source : GeometricSource :=
  D.base.source

/-- Tilt one is the existing quarter-gap reference law. -/
def unit : Tilt := ⟨1,by norm_num,by norm_num⟩

/-- Ordinary counting gives one odd tick in four in the limiting law. -/
theorem unit_p : unit.p = 1/4 := by norm_num [unit,p]

/-- Unit weight recovers the exponential rate of Conjecture C. -/
theorem unit_t : unit.t = Real.log (4/3) := by norm_num [unit,t]

/-- At unit weight the reference laws coincide on every gap cylinder. -/
theorem unit_law : unit.law = Quarter.law := by
  funext u
  unfold law Quarter.law
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [gap,unit_p,Quarter.gap]
  norm_num

end Tilt
end StationaryWords
