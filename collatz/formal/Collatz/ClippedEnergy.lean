module

public import Collatz.ClockGroups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stop a trit difference at parents where the stationary density is
too large. This bounds its ordinary mean square by M times the signal
energy. No upper bound on the stationary density is assumed. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory TritPrice

/-- Gate the contribution using the density before seeing the next trit. -/
def gate (M : ℝ) (i z : ℕ) : ℝ := if stationaryMass.mass i z * unitScale i ≤ M then 1 else 0

/-- The gate depends only on the parent. -/
theorem gate_level (M : ℝ) (i : ℕ) : OnLevel i (fun x => gate M i (x.val i)) :=
  ⟨gate M i,fun _ => rfl⟩

/-- At one parent the unnormalized square cost equals the energy
times the density on the parent, including the zero-mass case. -/
theorem child_square (u : ZMod 3 → ℝ) (hu : ∀ a, 0 ≤ u a) {D : ℝ} (pD : 0 < D) :
    (∑ a, ((u a - (∑ b, u b)/3)*D)^2) / D = ((∑ b, u b)/3 * D) * energy u := by
  let t := ∑ b, u b
  have pos : 0 ≤ t := sum_nonneg fun a _ => hu a
  rcases pos.eq_or_lt with z|p
  · have zero (a) : u a = 0 := le_antisymm ((single_le_sum (f := u)
      (fun a _ => hu a) (mem_univ a)).trans z.ge) (hu a)
    simp [zero]
  unfold energy
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro a _
  change ((u a - t/3)*D)^2 / D = t/3 * D * ((u a - t/3)^2 / (t/3))
  field_simp

/-- Estimate a single masked trit difference, before summing over times. -/
theorem clipped_energy {M : ℝ} (hm : 0 ≤ M) {i : ℕ} (hi : 1 ≤ i)
    (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (dom : ∀ z < 3^i, ∑ a, children i f z a ≤ stationaryMass.mass i z) :
    (∫ x, (tritDelta i f x * gate M i (x.val i))^2 ∂uniformUnits) ≤ M * tritEnergy i f := by
  unfold tritDelta
  erw [integral_children hi (fun z y =>
    ((f y - (∑ a, children i f z a)/3)*unitScale (i+1)*gate M i z)^2)]
  have en (z) := energy_nonneg (children i f z) (fun _ => hf _)
  rw [sum_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (show unitTable i ⊆ range (3^i) from filter_subset _ _)
    (fun z _ _ => en z)) hm)
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  have e : (∑ a, children i f z a)/3 * unitScale (i+1) ≤ stationaryMass.mass i z * unitScale i := by
    have d := mul_le_mul_of_nonneg_right (dom _ (mem_range.mp (mem_filter.mp hz).1))
      (scale_pos i).le
    rw [show unitScale (i+1) = unitScale i * 3 by unfold unitScale; rw [pow_succ]; ring]
    linarith
  unfold gate
  split
  · rename_i h
    simp only [mul_one]
    exact (child_square (children i f z) (fun _ => hf _) (scale_pos (i+1))).trans_le
      (mul_le_mul_of_nonneg_right (e.trans h) (en _))
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_div]
  exact mul_nonneg hm (en _)

/-- The centered contribution at a trit from one clock value. -/
def timedDelta (r : ℕ → ℕ) (M : ℝ) (i s : ℕ) (x : TernaryUnit) :=
  tritDelta i (clockChoice r i s) x * gate M i (x.val i)

/-- A finite collection of clocks at the same trit still has zero
pairing against the older digits. -/
theorem timed_diff (r : ℕ → ℕ) (M : ℝ) {i : ℕ} (hi : 1 ≤ i) (S : Finset ℕ) :
    TritDiff i (fun x => ∑ s ∈ S, timedDelta r M i s x) := by
  have e : (fun x => ∑ s ∈ S, timedDelta r M i s x) =
      fun x => tritDelta i (clockGroup r i S) x * gate M i (x.val i) := by
    funext x
    unfold clockGroup
    simp only [delta_sum,timedDelta,sum_mul]
  rw [e]
  exact (delta_diff hi _).mask (gate_level _ _)

/-- Uniform budget on the mean square for each block of times. -/
theorem timed_square (r : ℕ → ℕ) {M : ℝ} (hm : 0 ≤ M) {i : ℕ}
    (hi : 1 ≤ i) (S : Finset ℕ) :
    (∫ x, (∑ s ∈ S, timedDelta r M i s x)^2 ∂uniformUnits) ≤
      M * ∑ s ∈ S, timeEnergy i s := by
  have b := clipped_energy hm hi (clockGroup r i S)
    (fun z => sum_nonneg fun _ _ => clock_nonneg _ _ _) (fun _ => group_parent r i S)
  unfold clockGroup at b
  simp only [delta_sum,sum_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_left (group_energy r i S) hm)

end Collatz.InverseTree
