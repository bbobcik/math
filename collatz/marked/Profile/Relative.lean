import Profile.Interpolation

/-!
# Relative error and occupancy in the central window

At the last cut the weighted prefix ratio is exactly the observed
probability of the chosen count divided by its binomial mass. The
absolute estimate alone would lose control near the ends of the window.

The same interpolation controls the normalizations needed *before*
the last cut. This is stronger than knowing just the final occupancy.
It lets us build a conditioned coupling without evolving a prefix of zero
probability and without ever dividing the final tail bound by a rare event.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open Real Filter

variable {d k m : ℕ} {A B c : ℝ}

/-- The uniform lower bound needed to construct all the conditional
prefix laws, including the cut before the first full block. -/
structure Safe (c : ℝ) (k m : ℕ) : Prop extends Window c k m where
  lower : ∀ t ≤ k, ∀ x : ℤ, ¬3 ∣ x → 1/2 ≤ ratio k m t x

/-- Finite mean shifts stay bounded at *every* cut, uniformly in the
root. This follows by adding the error to the limiting correction. -/
theorem bounded_shift : ∃ H : ℝ, 0 < H ∧ ∀ t : ℕ, ∀ x : ℤ, ¬3 ∣ x → |shift t x| ≤ H := by
  obtain ⟨H,hH,h⟩ := correction_bound
  obtain ⟨B,hB,hb⟩ := shift_moment 0
  refine ⟨B+H,by positivity,?_⟩
  intro t x hx
  have he := hb t x hx
  rw [pow_zero,one_mul] at he
  have hu := abs_add_le (shift t x - correction x) (correction x)
  rw [sub_add_cancel] at hu
  exact hu.trans (add_le_add he (h x hx))

/-- The window and the prefix lower bound hold for all large k.
Only the common cutoff is chosen here, before m, t and x. -/
theorem Inputs.safe (p : Inputs d A B c) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, |center k m| ≤ radius c * √(k:ℝ) * log k → Safe c k m := by
  obtain ⟨C,hC,h⟩ := p.interpolate
  obtain ⟨H,hH,hh⟩ := bounded_shift
  filter_upwards [eventually_small p.positive
    (show (0:ℝ) < (1/2)/(C+6*H) by positivity)] with k hk
  intro m hm
  obtain ⟨w,hs⟩ := hk m hm
  refine ⟨w,?_⟩
  intro t ht x hx
  have ha : 0 ≤ scale k m := by unfold scale; positivity
  have he := (abs_le.mp (h k m w t ht x hx)).1
  have hl := neg_le_abs (slope k m * shift t x)
  rw [abs_mul] at hl
  have hv := mul_le_mul (slope_bound k m) (hh t x hx) (abs_nonneg _) (by positivity)
  have hu := mul_le_mul_of_nonneg_left (pow_le_of_le_one ha
    (show scale k m ≤ 1 by linarith only [w.small]) (show (2:ℕ) ≠ 0 by decide)) hC.le
  rw [le_div_iff₀ (by positivity)] at hs
  linarith only [he,hl,hv,hu,hs]

/-- At the final cut there is only one possible completion length,
zero. This is an exact ratio of bin probabilities, with no approximations. -/
theorem ratio_last (k m : ℕ) (x : ℤ) :
    ratio k m k x = bin k x m / chance k m := by
  have e : weight k m k = fun i => (1 / chance k m) * exactly m i := by
    funext i
    rw [finish]
    ring
  rw [ratio,uniform,e,hist_mul,bin,uniform]
  ring

/-- Every admissible bin in this window really is occupied.
Positivity is proved from the interpolation, never from an assumption
about the conditioning event. -/
theorem Safe.occupied (h : Safe c k m) (x : ℤ) (hx : ¬3 ∣ x) : 0 < bin k x m := by
  have he := h.lower k le_rfl x hx
  rw [ratio_last,le_div_iff₀ (chance_pos (feasible h.horizon h.small))] at he
  exact lt_of_lt_of_le (mul_pos (by norm_num) (chance_pos (feasible h.horizon h.small))) he

/-- The two equivalent ways of writing the order of the relative
error. The mixed square-root term is absorbed by the two squares. -/
private theorem scale_upper (k m : ℕ) (hk : 0 < k) :
    scale k m ^ 2 ≤ 2 * (1/k + (center k m)^2/(k:ℝ)^2) := by
  have hk' : (0:ℝ) < k := by positivity
  rw [scale,div_pow]
  field_simp
  nlinarith only [sq_nonneg (√(k:ℝ)-|center k m|),
    sq_sqrt hk'.le,sq_abs (center k m)]

/-- Use the limiting instead of the finite mean shift. The extra
cost is uniform down to the mode, where the desired error is O(1/k). -/
theorem Inputs.relative (p : Inputs d A B c) :
    ∃ C : ℝ, 0 < C ∧ ∀ k m, Window c k m → ∀ x : ℤ, ¬3 ∣ x →
      |bin k x m / chance k m -
        (1 + correction x * (center k m / ((k:ℝ) * variance)))| ≤
          C * (1/k + (center k m)^2/(k:ℝ)^2) := by
  -- At the final cut the interpolation still uses the actual
  -- centered mean. Its distance from the limiting shift is already
  -- O(1/k), small enough even for the central bin.
  obtain ⟨D,hD,h⟩ := p.interpolate
  obtain ⟨H,hH,hh⟩ := shift_moment 2
  refine ⟨(D+H)*2,by positivity,?_⟩
  intro k m w x hx
  have hs : |slope k m| ≤ 1 := by linarith only [slope_bound k m,w.small]
  have hi := hh k x hx
  rw [width_sq] at hi
  have he : |slope k m * (shift k x - correction x)| ≤ H * scale k m ^ 2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans ?_
    have hl := mul_le_mul_of_nonneg_left (scale_lower w.horizon m)
      (abs_nonneg (shift k x - correction x))
    have hu : (k:ℝ) * |shift k x - correction x| ≤ H := by
      linarith only [hi,abs_nonneg (shift k x - correction x)]
    linarith only [hl,mul_le_mul_of_nonneg_right hu (sq_nonneg (scale k m))]
  -- Both the interpolation error and the shift replacement are
  -- now bounded at scale a². Split the square only after adding them.
  rw [← ratio_last,show center k m / ((k:ℝ) * variance) = slope k m by unfold slope; ring]
  refine (abs_sub_le _ (1+slope k m * shift k x) _).trans ?_
  rw [show 1+slope k m * shift k x - (1+correction x * slope k m) =
    slope k m * (shift k x - correction x) by ring]
  refine (add_le_add (h k m w k le_rfl x hx) he).trans ?_
  rw [← add_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (scale_upper k m w.horizon) (by positivity)

end Collatz.Profile.Given

namespace Collatz.Profile
open Real Filter Given

/-- The relative approximation on a window of width γ √k log k.
The window, the error constant and the common lower cutoff precede
the total and the root. The binomial comparison is strictly positive,
and the actual frequency is strictly positive as well. -/
theorem relative_law :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      |center k m| ≤ γ * √(k:ℝ) * log k → ∀ x : ℤ, ¬3 ∣ x →
      0 < chance k m ∧ 0 < bin k x m ∧
      |bin k x m / chance k m - (1 + correction x * (center k m / ((k:ℝ) * (3/16))))| ≤
        C * (1/k + (center k m)^2/(k:ℝ)^2) := by
  obtain ⟨A,B,c,p⟩ := inputs
  obtain ⟨C,hC,h⟩ := p.relative
  refine ⟨radius c,C,radius_pos p.positive,hC,?_⟩
  filter_upwards [p.safe] with k hk
  intro m hm x hx
  have w := hk m hm
  exact ⟨chance_pos (feasible w.horizon w.small),w.occupied x hx,h k m w.toWindow x hx⟩

end Collatz.Profile
