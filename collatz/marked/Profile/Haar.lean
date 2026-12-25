import Profile.Completion
import Profile.Partition
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exact integrals of the continuous profile

Use multiplicative Haar probability on the compact group of 3-adic
units. The first two residue classes have mass 1/2 each. At every
higher precision a class divides into three equal pieces.

To identify a class mean with an integral, compare the integral with
mass times W on its children. The discrepancy on a parent is exactly
the sum of the signed discrepancies on the children. The uniform error
at arbitrarily fine precision therefore bounds the discrepancy on
the *fixed* initial class. No convergence along an exceptional set
and no interchange of an infimum with an integral is needed.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Finset Filter MeasureTheory
open Ternary.Critical (Target W W_zero W_child_sum child)
open scoped Topology

/-- Use Borel sets on the group of units. Keep the instance scoped
so clients need only open Collatz.Profile to use the integral formulas. -/
scoped instance rootsMeasurable : MeasurableSpace Roots := borel Roots

/-- This particular measurable structure is the Borel structure. -/
scoped instance rootsBorel : BorelSpace Roots := ⟨rfl⟩

/-- Haar measure scaled to give the entire compact group mass one. -/
def unitHaar : Measure Roots :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Roots)

/-- The only normalization used below. On all 3-adic integers additive
Haar probability would instead give the units mass 2/3. -/
instance : IsProbabilityMeasure unitHaar := ⟨Measure.haarMeasure_self⟩

/-- Translation is multiplication by a unit. -/
instance : unitHaar.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

/-- Every cylinder at the same precision has the same Haar mass. -/
theorem equal_classes (n : ℕ) (x y : Target) :
    unitHaar.real (cylinder n x) = unitHaar.real (cylinder n y) := by
  rw [← translate_class n x y,measureReal_def,measure_preimage_mul]
  rfl

/-- The factor 2 belongs only to the initial partition. At precision
n+1 there are two choices of the first digit and three for each other. -/
theorem class_measure (n : ℕ) (x : Target) :
    unitHaar.real (cylinder n x) = 1 / (2 * (3:ℝ)^n) := by
  induction n generalizing x with
  | zero =>
    have hu := measureReal_union (μ:=unitHaar) first_classes.2
      (cylinder_clopen _ _).isOpen.measurableSet
    rw [first_classes.1,probReal_univ,equal_classes 0 _ x,equal_classes 0 ⟨2,by decide⟩ x] at hu
    norm_num
    linarith
  | succ n ih =>
    have hu := measureReal_biUnion_finset (μ:=unitHaar) (cylinder_disjoint n x)
      (fun i _ => (cylinder_clopen _ _).isOpen.measurableSet)
    rw [← cylinder_union,ih] at hu
    -- Translate all three child cylinders into the same one before
    -- canceling the factor three. This works for every integer center.
    have he (i : ℕ) := equal_classes (n+1) (child n x i) x
    simp only [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hu
    rw [pow_succ,show (1:ℝ) / (2 * (3 ^ n * 3)) = 1 / (2 * 3 ^ n) / 3 by ring,hu]
    ring

/-- Continuity on a compact probability space ensures integrability
also on every cylinder used by the partition. -/
theorem integrable_density : Integrable density unitHaar :=
  continuous_profiles.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The signed error of the proposed formula before dividing by mass. -/
def integralError (n : ℕ) (x : Target) : ℝ :=
  (∫ u in cylinder n x, density u ∂unitHaar) - unitHaar.real (cylinder n x) * W n x

/-- Both terms are exactly additive. For W this uses its *mean*
recurrence, with the factor three canceled by the smaller class mass. -/
theorem split_error (n : ℕ) (x : Target) :
    integralError n x = ∑ i ∈ range 3, integralError (n+1) (child n x i) := by
  unfold integralError
  rw [sum_sub_distrib]
  congr 1
  · rw [cylinder_union]
    exact integral_biUnion_finset (range 3)
      (fun _ _ => (cylinder_clopen _ _).isOpen.measurableSet) (cylinder_disjoint n x)
      (fun _ _ => integrable_density.integrableOn)
  · simp only [class_measure,← mul_sum,W_child_sum]
    rw [pow_succ]
    ring

/-- Propagate the average error bound at precision n+1 back one
digit. Bounding the raw errors without the mass would cost three
per level, far too much for the available rate. -/
theorem coarser_error (n : ℕ) (E : ℝ)
    (h : ∀ x, |integralError (n+1) x| ≤ E * unitHaar.real (cylinder (n+1) x)) (x : Target) :
    |integralError n x| ≤ E * unitHaar.real (cylinder n x) := by
  rw [split_error]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i _ => h (child n x (i:ℕ)))).trans ?_)
  simp only [class_measure,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,pow_succ]
  exact le_of_eq (by ring)

/-- Haar interpretation of the Applegate–Lagarias functions. The
identity holds for every fixed class, even before refining it. -/
theorem class_integral (n : ℕ) (x : Target) :
    (∫ u in cylinder n x, density u ∂unitHaar) = unitHaar.real (cylinder n x) * W n x := by
  obtain ⟨B,c,_,hc,h⟩ := density_on_class
  -- Start at a cutoff m that can be chosen arbitrarily far beyond n.
  -- On each small class the pointwise error bounds its integral.
  have he (m : ℕ) (x : Target) :
      |integralError m x| ≤ B * rate c m * unitHaar.real (cylinder m x) := by
    have hi := norm_setIntegral_le_of_norm_le_const
      (f:=fun u => density u - W m x) (C:=B * rate c m)
      (measure_lt_top unitHaar (cylinder m x))
      (fun u hu => (Real.norm_eq_abs _).trans_le (h m x u hu))
    rw [integral_sub integrable_density.integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul,Real.norm_eq_abs] at hi
    exact hi
  -- After refinement only the error factor depends on m. The mass
  -- belongs to the original cylinder at n and remains fixed.
  have back (j : ℕ) (i : ℕ) (x : Target) :
      |integralError i x| ≤ B * rate c (i+j) * unitHaar.real (cylinder i x) := by
    induction j generalizing i x with
    | zero => exact he i x
    | succ j ih =>
      apply coarser_error
      intro y
      rw [show i+j.succ = i+1+j by omega]
      exact ih (i+1) y
  have hz : Tendsto (fun j => B * rate c (n+j) * unitHaar.real (cylinder n x)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((rate_zero hc).comp
      (tendsto_atTop_mono (fun j => Nat.le_add_left j n) tendsto_id)).const_mul B).mul_const
        (unitHaar.real (cylinder n x))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto hz (.of_forall fun j => back j n x)))

/-- The two first-digit means are 6/7 and 8/7. Each is integrated
against a class of Haar mass 1/2. Their average is exactly one. -/
theorem normalized_density : (∫ u, density u ∂unitHaar) = 1 := by
  have hu := setIntegral_union first_classes.2 (cylinder_clopen _ _).isOpen.measurableSet
    integrable_density.integrableOn integrable_density.integrableOn
  rw [first_classes.1,Measure.restrict_univ,class_integral,class_integral] at hu
  rw [hu]
  norm_num [class_measure,W_zero]

end Collatz.Profile
