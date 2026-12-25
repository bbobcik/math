import Marked.Statement
import Marked.Uniform

/-! The signed estimate and its sum over histories. Each test can be
chosen after fixing the root and both indices. -/
set_option autoImplicit false
noncomputable section
namespace Collatz.Marked
open MathFind.Bridge Finset Real
open scoped Classical

/-- Uniform signed estimate for the explicit block length used by
singletaps. No restriction on the root or on either index is required. -/
theorem marked_estimate : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ Estimate (2^60) K c := by
  obtain ⟨K,c,hK,hc,hs⟩ := signed block_settings
  refine ⟨K,c,hK,hc,?_⟩
  intro j h x Z hZ
  -- The original argument takes a test on words. Composing with history gives
  -- exactly the class of tests claimed here.
  have bound := hs j h x (fun w => Z (history _ h w)) (fun w => hZ _)
    (fun _ _ hv => congrArg Z (history_eq hv))
  simp_rw [increment_eq]
  unfold errorBound
  unfold decay sizeLog at bound
  rw [show (2:ℝ) + ((j+2:ℕ):ℝ) = 4 + j by push_cast; ring] at bound
  exact bound

/-- Unnormalized signed mass of a single history. Taking the absolute
value after grouping leaves cancellation within the history intact. -/
def mass (d j h : ℕ) (x : ℤ) (v : Fin (h+1) → ℕ) : ℝ :=
  avg ((h+1)*d) (fun w => if history d h w = v then increment d j h x w else 0)

/-- Pick the sign of each mass independently on any finite set of histories,
and zero off the set. There is no factor for the number of histories. -/
theorem sum_mass {d : ℕ} {K c : ℝ} (hb : Estimate d K c)
    (j h : ℕ) (x : ℤ) (s : Finset (Fin (h+1) → ℕ)) :
    ∑ v ∈ s, |mass d j h x v| ≤ errorBound d K c j h := by
  -- One choice of Z works simultaneously for the whole sum. Choosing a different
  -- test in an estimate for each v would lose a factor equal to the size of the
  -- support.
  let sign := fun v => if mass d j h x v < 0 then (-1:ℝ) else 1
  let Z := fun v => if v ∈ s then sign v else 0
  have hz (v) : |Z v| ≤ 1 := by unfold Z sign; split_ifs <;> norm_num
  refine le_trans ?_ ((le_abs_self _).trans (hb j h x Z hz))
  let f := fun v w => sign v * (if history d h w = v then increment d j h x w else 0)
  have he (v) : |mass d j h x v| = avg ((h+1)*d) (f v) := by
    unfold f
    rw [avg_mul]
    change _ = sign v * mass d j h x v
    by_cases hn : mass d j h x v < 0
    · simp [sign,hn,abs_of_neg hn]
    · simp [sign,hn,abs_of_nonneg (le_of_not_gt hn)]
  -- On any given word the indicators are disjoint. After exchanging two finite
  -- sums the inner sum is just Z times the increment.
  simp_rw [he]
  rw [← avg_sum _ s f]
  apply avg_mono
  intro w
  simp [f, Z, mul_ite, ite_mul]

/-- The sum over all histories has the same bound as one bounded test.
Unattainable histories have mass zero. Summability is included explicitly. -/
theorem total_mass : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ j h : ℕ, ∀ x : ℤ, Summable (fun v => |mass (2^60) j h x v|) ∧
      (∑' v, |mass (2^60) j h x v|) ≤ errorBound (2^60) K c j h := by
  obtain ⟨K,c,hK,hc,hb⟩ := marked_estimate
  refine ⟨K,c,hK,hc,?_⟩
  intro j h x
  -- Bound every finite partial sum by the same number. This formulation avoids
  -- specifying a rectangular box for the attainable vectors.
  have hs := summable_of_sum_le (fun v => abs_nonneg (mass (2^60) j h x v))
    (sum_mass hb j h x)
  exact ⟨hs, le_of_tendsto hs.hasSum (Filter.Eventually.of_forall (sum_mass hb j h x))⟩

end Collatz.Marked
