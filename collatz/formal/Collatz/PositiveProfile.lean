module

public import Collatz.DepthMean
public import Collatz.HalfErgodic

/-! The limiting density is positive at almost every unit. The zero
set must be invariant under halving up to a null set. Uniform orbit
coverage then rules out any intermediate probability for that set. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Filter Topology
open scoped ENNReal

/-- A measurable set is null for the stationary law precisely when
its points have density zero almost everywhere for uniform units. -/
theorem QuarterProfile.null_iff {f : TernaryUnit → ℝ} (p : QuarterProfile f)
    {s : Set TernaryUnit} (hs : MeasurableSet s) :
    quarterMeasure s = 0 ↔ ∀ᵐ x ∂uniformUnits, x ∈ s → f x ≤ 0 := by
  rw [p.2.2.2,withDensity_apply _ hs,setLIntegral_eq_zero_iff hs p.1.ennreal_ofReal]
  simp only [ENNReal.ofReal_eq_zero]

/-- Every measurable version of the quarter-gap density is strictly
positive almost everywhere. No uniform positive lower bound is used. -/
theorem QuarterProfile.positive {f : TernaryUnit → ℝ} (p : QuarterProfile f) :
    ∀ᵐ x ∂uniformUnits, 0 < f x := by
  let s := {x | f x ≤ 0}
  have hs : MeasurableSet s := measurableSet_le p.1 measurable_const
  have zero : quarterMeasure s = 0 :=
    (p.null_iff hs).mpr (Eventually.of_forall fun _ h => h)
  have pre : quarterMeasure (halfUnit ⁻¹' s) = 0 := by
    have a := half_le s
    rw [Measure.map_apply half_measurable hs,smul_apply,zero,smul_zero] at a
    exact nonpos_iff_eq_zero.mp a
  have h : halfUnit ⁻¹' s ≤ᵐ[uniformUnits] s :=
    (p.null_iff (hs.preimage half_measurable)).mp pre
  rcases half_zero_one hs h with z|full
  · exact (measure_eq_zero_iff_ae_notMem.mp z).mono (fun x hx => lt_of_not_ge hx)
  have ac : quarterMeasure ≪ uniformUnits := p.2.2.2 ▸ withDensity_absolutelyContinuous _ _
  have small : uniformUnits sᶜ = 0 := by
    rw [measure_compl hs (measure_ne_top _ _),measure_univ,full,tsub_self]
  have falsehood := ac small
  rw [measure_compl hs (measure_ne_top _ _),measure_univ,zero,tsub_zero] at falsehood
  exact (one_ne_zero falsehood).elim

/-- Normalized pruned counts approach an almost-everywhere positive
integrable density at individual depths, with the 1/189 mean rate. -/
theorem positive_depth_mean :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ (∀ᵐ x ∂uniformUnits, 0 < f x) ∧
      DepthMean f ∧ Tendsto (fun k => ∫ x, |treeProfile k x - f x| ∂uniformUnits) atTop (𝓝 0) := by
  obtain ⟨f,p,b,t⟩ := depth_mean
  exact ⟨f,p,p.positive,b,t⟩

end Collatz.InverseTree
