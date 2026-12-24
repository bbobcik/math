module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Relate uniform measure bounds to an almost-everywhere bound on a
Radon–Nikodym density. The measures are finite, so the measurable-set
integral comparison identifies the two pointwise bounds. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory
open scoped MeasureTheory NNReal ENNReal

/-- The measure μ has a measurable density between the real bounds,
with the bounds converted to nonnegative extended reals. -/
def DensityBetween {X : Type} [MeasurableSpace X] (a b : ℝ) (μ ν : Measure X) : Prop :=
  ∃ f : X → ℝ≥0∞, Measurable f ∧ μ = ν.withDensity f ∧
    ∀ᵐ x ∂ν, ENNReal.ofReal a ≤ f x ∧ f x ≤ ENNReal.ofReal b

/-- Density bounds and measure inequalities are equivalent for finite
measures. Negative real bounds are interpreted through `ENNReal.ofReal`. -/
theorem densityBetween_iff {X : Type} [MeasurableSpace X] (a b : ℝ)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    DensityBetween a b μ ν ↔ (ENNReal.ofReal a) • ν ≤ μ ∧ μ ≤ (ENNReal.ofReal b) • ν := by
  constructor
  · rintro ⟨f,_,rfl,h⟩
    constructor
    · rw [← withDensity_const]
      exact withDensity_mono (h.mono fun _ hx => hx.1)
    · rw [← withDensity_const]
      exact withDensity_mono (h.mono fun _ hx => hx.2)
  · rintro ⟨lower,upper⟩
    -- The upper measure bound makes μ absolutely continuous with respect to ν.
    have ac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul upper
    let f := μ.rnDeriv ν
    have hf : Measurable f := Measure.measurable_rnDeriv μ ν
    have eq : μ = ν.withDensity f := (Measure.withDensity_rnDeriv_eq μ ν ac).symm
    refine ⟨f,hf,eq,?_⟩
    -- Compare the integrals over every measurable set, then recover the
    -- pointwise inequalities outside a ν-null set.
    have lo : (fun _ : X => ENNReal.ofReal a) ≤ᵐ[ν] f := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
      intro s hs _
      rw [← withDensity_apply _ hs, withDensity_const,
        ← withDensity_apply f hs, ← eq]
      exact lower s
    have hi : f ≤ᵐ[ν] (fun _ : X => ENNReal.ofReal b) := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
      intro s hs _
      rw [← withDensity_apply f hs, ← eq,
        ← withDensity_apply _ hs, withDensity_const]
      exact upper s
    exact lo.and hi

end Collatz.InverseTree
