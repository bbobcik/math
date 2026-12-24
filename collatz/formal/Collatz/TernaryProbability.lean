module

public import Collatz.CylinderAlgebra
public import Collatz.TernaryIntervals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Turn consistent finite masses into a probability measure by
partitioning the real unit interval repeatedly. The resulting measure
is unique since finite-precision cylinders determine all inequalities
between finite measures. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree.TernaryMass
open MeasureTheory MeasurableSpace
open scoped ENNReal Classical
variable (W : TernaryMass)

/-- Sample a compatible unit from a uniform point of [0,1).
Values outside this interval have no weight in the construction. -/
def code (t : ℝ) : TernaryUnit :=
  if ht : t ∈ Set.Ico (0:ℝ) 1 then (W.code_exists t ht).choose
  else TernaryUnit.ofNat 1 (by decide)

/-- Inside the sampling interval the preimage is exactly the assigned
subinterval, with an empty interval for a zero-mass cylinder. -/
theorem code_cell (n z : ℕ) (hz : z < 3^n) :
    W.code ⁻¹' cell n z ∩ Set.Ico (0:ℝ) 1 =
      Set.Ico (W.left n z) (W.left n z + W.mass n z) := by
  ext t
  by_cases ht : t ∈ Set.Ico (0:ℝ) 1
  · rw [Set.mem_inter_iff,and_iff_left ht,Set.mem_preimage,cell,Set.mem_ofPred_eq,
      code,dite_eq_left ht]
    exact (W.code_exists t ht).choose_spec n z hz
  exact iff_of_false (fun h => ht h.2) (fun h => ht (W.interval_subset n z hz h))

/-- The extension outside [0,1) is constant. -/
theorem code_cell_measurable (n z : ℕ) (hz : z < 3^n) :
    MeasurableSet (W.code ⁻¹' cell n z) := by
  let I := Set.Ico (0:ℝ) 1
  have inside : MeasurableSet (W.code ⁻¹' cell n z ∩ I) := by
    unfold I
    rw [W.code_cell n z hz]
    exact measurableSet_Ico
  have outside : W.code ⁻¹' cell n z ∩ Iᶜ =
      (fun _ : ℝ => TernaryUnit.ofNat 1 (by decide)) ⁻¹' cell n z ∩ Iᶜ := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_compl_iff]
    exact and_congr_left (fun ht => by rw [code,dite_eq_right ht])
  have other : MeasurableSet (W.code ⁻¹' cell n z ∩ Iᶜ) := by
    rw [outside]
    exact (measurable_const (cell_measurable n z)).inter measurableSet_Ico.compl
  rw [← Set.inter_union_compl (W.code ⁻¹' cell n z) I]
  exact inside.union other

/-- All tests of finite precision have measurable preimages. -/
theorem code_measurable : Measurable W.code := by
  apply measurable_generateFrom (s := cylinderAlgebra)
  intro s hs
  obtain ⟨n,t,_,valid,rfl⟩ := assemble_cells hs
  simp only [Set.preimage_iUnion]
  exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion
    fun h => W.code_cell_measurable n z (valid z h).1

/-- The probability on infinite units extending the finite masses. -/
def probability : Measure TernaryUnit :=
  (volume.restrict (Set.Ico (0:ℝ) 1)).map W.code

/-- Each cylinder receives the assigned mass at its own precision. -/
theorem probability_cell (n z : ℕ) (hz : z < 3^n) :
    W.probability (cell n z) = ENNReal.ofReal (W.mass n z) := by
  rw [probability,Measure.map_apply W.code_measurable (cell_measurable n z),
    Measure.restrict_apply (W.code_cell_measurable n z hz),W.code_cell n z hz,
    Real.volume_Ico,add_sub_cancel_left]

/-- Every sample has some compatible unit as its image. -/
instance : IsProbabilityMeasure W.probability := by
  constructor
  rw [probability,Measure.map_apply W.code_measurable MeasurableSet.univ]
  simp [Real.volume_Ico]

/-- The extension is characterized by the finite unit cylinders. -/
theorem probability_unique (μ : Measure TernaryUnit) [IsFiniteMeasure μ]
    (h : ∀ n : ℕ, 1 ≤ n → ∀ z < 3^n, z%3 ≠ 0 → μ (cell n z) = ENNReal.ofReal (W.mass n z)) :
    μ = W.probability := by
  apply le_antisymm <;> apply (measure_le_cells _ _).mpr <;> intro n hn z hz hu <;>
    rw [W.probability_cell n z hz,h n hn z hz hu]

end Collatz.InverseTree.TernaryMass
