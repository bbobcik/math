module

public import Collatz.GeometricSource

/-!
# Product distributions of independent gaps

Independent gap samples. The input is a positive sequence of
one-gap probabilities whose tick-weighted sum gives the mean a.
Stationarity and finite word entropy then follow at every length.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.ProductGaps
variable (gap : ℕ → ℝ)

/-- The cylinder probability of a list of independent draws. -/
def law (w : List ℕ) := (w.map gap).prod

variable (pos : ∀ i, 0 < gap i) (mass : HasSum gap 1)
  {a : ℝ} (avg : HasSum (fun i => gap i * ((i : ℝ) + 1)) a)

include pos in
/-- Every finite word is available as a reference event for logarithmic comparisons. -/
theorem positive (w : List ℕ) : 0 < law gap w := by
  induction w with
  | nil => simp [law]
  | cons i w ih =>
    change 0 < gap i * law gap w
    exact mul_pos (pos _) ih

/-- Independence factors the probability at any cut between gaps. -/
theorem append (u v : List ℕ) : law gap (u ++ v) = law gap u * law gap v := by
  simp [law]

/-- The one-letter marginal recovers the original waiting-time law. -/
theorem one (i : ℕ) : law gap [i] = gap i := by simp [law]

include pos mass avg in
/-- The product law meets the stationary constraints at the given tick budget. -/
theorem bounded : Bounded a (law gap) := by
  have prob (w) : 0 ≤ law gap w ∧ law gap w ≤ 1 := by
    refine ⟨(positive gap pos w).le, ?_⟩
    induction w with
    | nil => simp [law]
    | cons i w ih =>
      have le := le_hasSum mass i (fun j _ => (pos _).le)
      exact (mul_le_of_le_one_left (positive gap pos w).le le).trans ih
  refine ⟨⟨by simp [law], prob, ?_⟩, fun i => prob [i], ?_⟩
  · intro w
    constructor
    · simpa only [one_mul, law, List.map_cons, List.prod_cons] using mass.mul_right (law gap w)
    simpa only [append, one, mul_one] using mass.mul_left (law gap w)
  · intro t
    simp only [one]
    exact (avg.summable.sum_le_tsum t (fun i _ =>
      mul_nonneg (pos _).le (by positivity))).trans_eq avg.tsum_eq

end StationaryWords.ProductGaps
