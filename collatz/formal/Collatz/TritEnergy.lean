module

public import Collatz.TritPrice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Unnormalized trit variance divided by the mean. It is homogeneous,
subadditive on nonnegative vectors, and agrees with twice the normalized
Fourier signal when total mass is one. -/

@[expose] public section
noncomputable section
namespace TritPrice
open Finset

/-- The sum of squared deviations from the mean, divided by that mean. -/
def energy (u : ZMod 3 → ℝ) :=
  ∑ x, (u x - (∑ y, u y)/3)^2 / ((∑ y, u y)/3)

/-- Nonnegative vectors have nonnegative mean and energy. -/
theorem energy_nonneg (u : ZMod 3 → ℝ) (hu : ∀ x, 0 ≤ u x) : 0 ≤ energy u := by
  unfold energy
  apply sum_nonneg
  intro x _
  exact div_nonneg (sq_nonneg _) (div_nonneg (sum_nonneg fun x _ => hu x) (by norm_num))

/-- Homogeneity holds also for zero and negative real scale factors. -/
theorem energy_scale (u : ZMod 3 → ℝ) (c : ℝ) :
    energy (fun x => c * u x) = c * energy u := by
  by_cases hc : c = 0
  · subst c; simp [energy]
  unfold energy
  simp only [← mul_sum]
  calc
    _ = ∑ x, c * ((u x - (∑ y, u y)/3)^2 / ((∑ y, u y)/3)) := by
      apply sum_congr rfl
      intro x _
      by_cases hm : (∑ y, u y) = 0
      · simp [hm]
      · field_simp
    _ = _ := by rw [mul_sum]

/-- Constant vectors have no deviation from their mean. -/
theorem energy_const (c : ℝ) : energy (fun _ => c) = 0 := by
  simp [energy]

/-- Translating the trit labels permutes the terms and preserves energy. -/
theorem energy_shift (u : ZMod 3 → ℝ) (d : ZMod 3) :
    energy (fun x => u (x+d)) = energy u := by
  have hs : (∑ x, u (x+d)) = ∑ x, u x := Equiv.sum_comp (Equiv.addRight d) u
  unfold energy
  simp only [hs]
  exact Equiv.sum_comp (Equiv.addRight d)
    (fun x : ZMod 3 => (u x - (∑ y, u y)/3)^2 / ((∑ y, u y)/3))

/-- On total mass one, the variance is twice the nontrivial Fourier signal. -/
theorem energy_signal (u : ZMod 3 → ℝ) (h : ∑ x, u x = 1) :
    energy u = 2*TritPrice.signal u := by
  have hs := h
  rw [sum_three] at hs
  unfold energy signal
  rw [h,sum_three,sum_three]
  ring_nf
  linarith

/-- If a nonnegative vector has zero total mass, it is identically zero. -/
private theorem zero_of_mass (u : ZMod 3 → ℝ) (hu : ∀ x, 0 ≤ u x)
    (h : (∑ x, u x) = 0) : u = 0 := by
  funext x
  have hx : u x ≤ ∑ y, u y := Finset.single_le_sum (fun y _ => hu y) (mem_univ x)
  simp only [Pi.zero_apply]
  rw [h] at hx
  linarith [hu x]

/-- Scalar two-term Cauchy inequality, with both denominators positive. -/
private theorem scalar (a b p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (a+b)^2/(p+q) ≤ a^2/p + b^2/q := by
  have h : 0 ≤ (a*q-b*p)^2 := sq_nonneg _
  apply (div_le_iff₀ (by positivity)).2
  field_simp
  nlinarith

/-- Combining nonnegative trit vectors cannot increase energy beyond the
sum of their energies. Zero total mass is handled separately. -/
theorem energy_add (u v : ZMod 3 → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    energy (fun x => u x + v x) ≤ energy u + energy v := by
  have mu : 0 ≤ ∑ x, u x := sum_nonneg fun x _ => hu x
  have mv : 0 ≤ ∑ x, v x := sum_nonneg fun x _ => hv x
  by_cases zu : (∑ x, u x) = 0
  · have e := zero_of_mass u hu zu
    subst u
    simp [energy]
  by_cases zv : (∑ x, v x) = 0
  · have e := zero_of_mass v hv zv
    subst v
    simp [energy]
  have pu : 0 < (∑ x, u x)/3 := by positivity
  have pv : 0 < (∑ x, v x)/3 := by positivity
  unfold energy
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [sum_add_distrib]
  have h := scalar (u x-(∑ y, u y)/3) (v x-(∑ y, v y)/3)
    ((∑ y, u y)/3) ((∑ y, v y)/3) pu pv
  convert h using 1; ring_nf

/-- A finite mixture has energy at most the sum of its components' energies. -/
theorem energy_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 3 → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) :
    energy (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, energy (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [energy]
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (energy_add _ _ (hf a) (fun x => sum_nonneg fun i _ => hf i x)).trans
      (add_le_add (le_refl _) ih)

end TritPrice
