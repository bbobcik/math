module

public import Collatz.ProductGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The geometric law of mean four

Independent positive gaps of mean four. Recording the number of
even steps before each odd tick gives indices starting at zero.
Log probability is affine in the word length and total tick cost.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open Filter Topology Real

/-- Probability of i failures before the first success with success probability one quarter.
-/
def gap (i : ℕ) := (1 : ℝ) / 4 * (3 / 4 : ℝ) ^ i

/-- Independent gaps give the product probability of a finite list. -/
def law (w : List ℕ) := (w.map gap).prod

/-- The geometric series accounts for every possible waiting time. -/
theorem gap_sum : HasSum gap 1 := by
  have t := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num)).mul_left (1 / 4 : ℝ)
  norm_num at t
  exact t

/-- Including the successful tick gives a mean wait of four ticks. -/
theorem gap_mean : HasSum (fun i => gap i * ((i : ℝ) + 1)) 4 := by
  have t := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(3 / 4 : ℝ)‖ < 1)).mul_left (1 / 4 : ℝ)
  norm_num at t
  rw [show (4 : ℝ) = 3 + 1 by norm_num]
  apply (t.add gap_sum).congr_fun
  intro i
  unfold gap
  ring

/-- Every finite word is available as a reference event for logarithmic comparisons. -/
theorem positive (w : List ℕ) : 0 < law w :=
  ProductGaps.positive gap (by intro i; unfold gap; positivity) w

/-- Independence factors the probability at any cut between gaps. -/
theorem append (u v : List ℕ) : law (u ++ v) = law u * law v :=
  ProductGaps.append gap u v

/-- The one-letter marginal recovers the original waiting-time law. -/
theorem one (i : ℕ) : law [i] = gap i :=
  ProductGaps.one gap i

/-- The product law meets the stationary constraints at the four-tick budget. -/
theorem bounded : Bounded 4 law :=
  ProductGaps.bounded gap (by intro i; unfold gap; positivity) gap_sum gap_mean

/-- The reference law is admissible for the entropy optimization. -/
theorem member : law ∈ domain := ⟨4, bounded⟩

/-- The reference process uses the full mean budget of four ticks per gap. -/
theorem mean_four : mean law = 4 := by
  apply (moment_sum member).unique
  exact gap_mean.congr_fun (fun i => by rw [moment, one])

/-- The factor 1/3 per gap makes the additional rate per tick log(4/3). -/
theorem surprise (m : ℕ) (u : Word m) :
    -log (law (Word.list m u)) = m * log 3 + Word.ticks m u * log (4 / 3) := by
  induction m with
  | zero => simp [Word.list, Word.ticks, law]
  | succ m ih =>
    have step (i : ℕ) : -log (gap i) = log 3 + ((i : ℝ) + 1) * log (4 / 3) := by
      unfold gap
      rw [log_mul (by norm_num) (by positivity), log_pow,
        log_div (by norm_num) (by norm_num), log_one,
        log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
      ring
    change - log (gap u.1 * law (Word.list m u.2)) = _
    rw [log_mul (by unfold gap; positivity) (positive _).ne', Word.ticks, Nat.cast_succ]
    linarith [step u.1, ih u.2]

/-- Connect the one-in-four distribution to the common entropy comparison. -/
def source : GeometricSource :=
  ⟨law, member, positive, append, log 3, log (4 / 3), surprise⟩

/-- Expected cost of using the geometric probabilities to predict a
word drawn from a different stationary law. -/
def price (p : Law) := log 3 + mean p * log (4 / 3)

/-- Expected log loss against the product law adds over coordinates by stationarity. -/
theorem cross {p : Law} (hp : p ∈ domain) (n : ℕ) :
    HasSum (fun u => p (Word.list n u) * -log (law (Word.list n u))) (n * price p) :=
  source.cross hp n

/-- Independence makes the entropy of n gaps exactly n times the geometric entropy. -/
theorem joint (n : ℕ) : Word.joint law n = n * GapEntropy.geometric 4 := by
  have t := cross member n
  have eq : price law = GapEntropy.geometric 4 := by
    unfold price GapEntropy.geometric
    rw [mean_four, show (4 : ℝ) - 1 = 3 by norm_num, log_div (by norm_num) (by norm_num)]
    ring
  rw [eq] at t
  exact (Word.summable_entropy member n).hasSum.unique
    (t.congr_fun (fun _ => by rw [negMulLog_def]; ring))

/-- Relative entropy of any length-n law against the geometric law.
Each summand includes the linear correction and is nonnegative. -/
theorem divergence {p : Law} (hp : p ∈ domain) (n : ℕ) :
    HasSum (fun u => FiniteEntropy.loss (p (Word.list n u)) (law (Word.list n u)))
      (n * price p - Word.joint p n) :=
  source.divergence hp n

/-- A single cylinder with changed mass forces a strict entropy-rate
loss, since stationarity bounds every block from below by its rate. -/
theorem rigidity {p : Law} (hp : p ∈ domain) :
    rate Word.joint p ≤ price p ∧ (rate Word.joint p = price p → p = law) :=
  source.rigidity hp

/-- The mixture label costs only a bounded amount per word, hence
the geometric law must be extreme among finite-mean stationary laws. -/
theorem extreme : Extreme domain law :=
  source.extreme

end StationaryWords.Quarter
