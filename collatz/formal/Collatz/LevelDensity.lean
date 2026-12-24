module

public import Collatz.UniformTail
public import Collatz.MeanLimit
public import Collatz.DepthStatement
import Mathlib.Tactic.Ring

/-! A compatible finite probability table gives exact cylinder averages.
This file transfers finite sum distances to the inverse limit and
identifies any L¹ limit with a density of the specified probability. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree.TernaryMass
open Finset MeasureTheory Real Filter Topology
open scoped ENNReal
variable (W : TernaryMass)

/-- Density of the n-trit table with respect to uniform units.
Only positive precision is used when integrating this function. -/
def level (n : ℕ) (x : TernaryUnit) := W.mass n (x.val n) * unitScale n

/-- Finite tables are integrable even without a bound common to all n. -/
theorem integrable (n : ℕ) : Integrable (W.level n) uniformUnits :=
  integrable_level n (fun z => W.mass n z * unitScale n) _

/-- The levels are nonnegative pointwise. -/
theorem level_nonneg (n : ℕ) (x : TernaryUnit) : 0 ≤ W.level n x :=
  mul_nonneg (W.nonneg _ _ (x.lt _)) (scale_pos _).le

/-- A level density integrates every function of that many trits
as if it were the full probability. -/
theorem test_level {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    (∫ x, W.level n x * g (x.val n) ∂uniformUnits) =
      ∫ x, g (x.val n) ∂W.probability := by
  let f (z) := W.mass n z * unitScale n * g z
  have t := integral_level n f uniformUnits
  have pos := scale_pos n
  refine t.trans ?_
  rw [integral_level]
  apply sum_congr rfl
  intro z hz
  have r := mem_range.mp hz
  rw [measureReal_def,measureReal_def,W.probability_cell _ _ r,
    ENNReal.toReal_ofReal (W.nonneg _ _ r)]
  unfold f
  by_cases hu : z%3 = 0
  · have e : W.mass n z = 0 := by
      cases n with
      | zero => omega
      | succ m => exact W.nonunit _ _ r hu
    simp [e]
  rw [uniform_cell hn r hu,ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- A coarser cylinder therefore receives its prescribed probability
as soon as the working precision reaches its level. -/
theorem integral_cell {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) {z : ℕ} (hz : z < 3^l) :
    (∫ x in cell l z, W.level n x ∂uniformUnits) = W.mass l z := by
  let g (y : ℕ) : ℝ := if y%3^l = z then 1 else 0
  have e (x : TernaryUnit) : g (x.val n) =
      (cell l z).indicator (fun _ => (1:ℝ)) x := by
    by_cases b : x.val l = z <;> simp [g,x.project h,Set.indicator,cell,b]
  have e' (x : TernaryUnit) : W.level n x * (cell l z).indicator (fun _ => (1:ℝ)) x =
      (cell l z).indicator (W.level n) x := by
    by_cases b : x ∈ cell l z <;> simp [b]
  have t := W.test_level (hl.trans h) g
  simp_rw [e,e'] at t
  rw [integral_indicator (cell_measurable _ _),
    integral_indicator_const _ (cell_measurable _ _),smul_eq_mul,mul_one,measureReal_def,
    W.probability_cell _ _ hz,ENNReal.toReal_ofReal (W.nonneg _ _ hz)] at t
  exact t

/-- The mean error between two levels is precisely the finite sum
distance to the distribution with uniform unrevealed digits. -/
theorem level_error {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) :
    meanError uniformUnits (W.level n) (W.level l) =
      ∑ z ∈ range (3^n), |W.mass n z - W.flat l n z| := by
  let g (z) := |W.mass n z * unitScale n - W.mass l (z%3^l) * unitScale l|
  have e : meanError uniformUnits (W.level n) (W.level l) =
      ∫ x, g (x.val n) ∂uniformUnits := by simp [meanError,level,g,TernaryUnit.project _ h]
  rw [e,integral_level]
  apply sum_congr rfl
  intro z hz
  have r := mem_range.mp hz
  have pos := scale_pos n
  unfold g flat
  by_cases hu : z%3 = 0
  · have zero {a b : ℕ} (ha : 1 ≤ a) (hb : b < 3^a) (hb' : b%3=0) :
        W.mass a b = 0 := by
      cases a with
      | zero => omega
      | succ i => exact W.nonunit _ _ hb hb'
    have low : (z%3^l)%3 = 0 := by rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
    simp [zero (hl.trans h) r hu,zero hl (Nat.mod_lt z (by positivity)) low]
  rw [measureReal_def,uniform_cell (hl.trans h) r hu,ENNReal.toReal_ofReal (by positivity),
    one_div,inv_mul_eq_div,← abs_of_pos pos,← abs_div]
  rw [abs_of_pos pos,sub_div,mul_div_cancel_right₀ _ pos.ne']

/-- Any nonnegative mean limit of these finite densities represents
the probability on the entire generated σ-algebra. -/
theorem density_of_limit {f : TernaryUnit → ℝ} (hf : Integrable f uniformUnits)
    (pos : ∀ x, 0 ≤ f x)
    (t : Tendsto (fun n => meanError uniformUnits (W.level n) f) atTop (𝓝 0)) :
    W.probability = uniformUnits.withDensity (fun x => ENNReal.ofReal (f x)) := by
  have : IsFiniteMeasure (uniformUnits.withDensity (fun x => ENNReal.ofReal (f x))) :=
    isFiniteMeasure_withDensity hf.lintegral_lt_top.ne
  symm
  apply W.probability_unique
  intro l hl z hz _
  rw [withDensity_apply _ (cell_measurable _ _),
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall pos)]
  apply congrArg ENNReal.ofReal
  have e : |W.mass l z - ∫ x in cell l z, f x ∂uniformUnits| ≤ 0 := by
    apply ge_of_tendsto t
    filter_upwards [eventually_ge_atTop l] with n hn
    rw [← W.integral_cell hl hn hz]
    exact set_error (W.integrable _) hf _
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp e)).symm

end Collatz.InverseTree.TernaryMass
