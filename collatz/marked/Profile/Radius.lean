import Profile.Early

/-!
# Choosing a logarithmic window once for all cuts

The chosen total stays within γ √k log k of k/4. The number γ can
be small but must be fixed before k, the total, the root and all cuts.
We choose it from the decay exponent available in the two arithmetic
estimates. The factor 40 below is only a convenient separation of two cases.

If 32 t a > 1, the early estimate is unavailable. Then k ≤ (2+t)^40.
Thus exp(32 k a²), the main cost of conditioning, can be absorbed by
half of exp(−c log²(2+t)). We keep a polynomial factor in t explicitly.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open Real Filter
open scoped Topology

/-- A sufficient radius for both the histogram and the history estimate.
The numerical denominator is 2 × 64 × 40². -/
def radius (c : ℝ) : ℝ := min 1 (√(c/204800))

/-- The window still grows faster than a fixed number of standard deviations. -/
theorem radius_pos {c : ℝ} (hc : 0 < c) : 0 < radius c := by unfold radius; positivity

/-- This particular inequality pays for the worst late cut. -/
theorem radius_cost {c : ℝ} (hc : 0 < c) : 204800 * radius c ^ 2 ≤ c := by
  have he := pow_le_pow_left₀ (radius_pos hc).le (show radius c ≤ √(c/204800) from
    min_le_right _ _) 2
  rw [sq_sqrt (by positivity)] at he
  linarith

/-- The finite estimates use only the displayed threshold conditions.
In particular no condition in this structure depends on the root. -/
structure Window (c : ℝ) (k m : ℕ) : Prop where
  positive : 0 < c
  horizon : 0 < k
  central : |center k m| ≤ radius c * √(k:ℝ) * log k
  small : scale k m ≤ 1/8

/-- Since log k ≤ 4(k^(1/4)−1), the common bound tends to zero.
Use two square roots to keep all powers in subsequent estimates integral. -/
theorem fourth_root {k m : ℕ} {c : ℝ} (hk : 0 < k)
    (h : |center k m| ≤ radius c * √(k:ℝ) * log k) :
    scale k m ≤ 4 / √√(k:ℝ) := by
  have hp : (0:ℝ) < k := by positivity
  have hl := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have he := log_le_sub_one_of_pos (show (0:ℝ) < √√(k:ℝ) by positivity)
  rw [log_sqrt (by positivity),log_sqrt (by positivity)] at he
  have hd : |center k m| ≤ √(k:ℝ) * log k := by
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sqrt_nonneg _)
      (min_le_left _ _)) hl
  have hs : √(k:ℝ) + |center k m| ≤ 4 * √(k:ℝ) * √√(k:ℝ) := by
    linarith only [hd,mul_le_mul_of_nonneg_left he (sqrt_nonneg (k:ℝ)),sqrt_nonneg (k:ℝ)]
  rw [scale,div_le_div_iff₀ hp (by positivity)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ √√(k:ℝ))).trans ?_
  rw [mul_assoc,← sq,sq_sqrt (by positivity),mul_assoc,← sq,sq_sqrt (by positivity)]

/-- A depth threshold valid simultaneously for all the prescribed
totals. The additional ε will allow a uniform lower bound on masses. -/
theorem eventually_small {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, |center k m| ≤ radius c * √(k:ℝ) * log k →
      Window c k m ∧ scale k m ≤ ε := by
  have ht : Tendsto (fun k : ℕ => 4 / √√(k:ℝ)) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_div_atTop _
  filter_upwards [eventually_gt_atTop 0,ht.eventually
    (gt_mem_nhds (show (0:ℝ) < min (1/8) ε by positivity))] with k hk hb
  intro m hm
  have hi := (fourth_root hk hm).trans hb.le
  exact ⟨⟨hc,hk,hm,hi.trans (min_le_left _ _)⟩,hi.trans (min_le_right _ _)⟩

variable {c : ℝ} {k m : ℕ}

/-- k is polynomial in the location of every late cut. A large
exponent lets the estimate cover the whole transition region. -/
theorem Window.late (w : Window c k m) {t : ℕ} (ht : 1 < 32 * (t:ℝ) * scale k m) :
    (k:ℝ) ≤ (2+(t:ℝ))^40 := by
  have hk := w.horizon
  have h := ht.trans_le (mul_le_mul_of_nonneg_left (fourth_root hk w.central) (by positivity))
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at h
  have hw : √√(k:ℝ) ≤ (2+(t:ℝ))^10 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ 2+t by simp) 9
    rw [pow_succ]
    linarith only [h,mul_le_mul_of_nonneg_right hh (show 0 ≤ 2+(t:ℝ) by positivity),
      Nat.cast_nonneg (α:=ℝ) t]
  have e := pow_le_pow_left₀ (by positivity) hw 4
  rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity),
    ← pow_mul] at e
  exact e

/-- Use the window in the exponent before applying the elementary
inverse-mass bound. A factor exp(64) does not depend on the horizon. -/
theorem Window.exponent (w : Window c k m) :
    32 * k * scale k m ^ 2 ≤ 64 + 64 * radius c ^ 2 * log k ^ 2 := by
  have hk : (0:ℝ) < k := by exact_mod_cast w.horizon
  have hd := pow_le_pow_left₀ (abs_nonneg _) w.central 2
  rw [mul_pow,mul_pow,sq_sqrt hk.le] at hd
  apply le_of_mul_le_mul_left _ hk
  rw [show (k:ℝ)*(32*k*scale k m^2) = 32*((k:ℝ)*scale k m)^2 by ring,scale_mul w.horizon]
  nlinarith only [hd,sq_sqrt hk.le,sq_nonneg (√(k:ℝ)-|center k m|)]

/-- Keep half of the decay at cut t even after dividing by a rare
bin. The remaining factor k+1 is polynomial at every late cut. -/
theorem Window.late_weight (w : Window c k m) {t : ℕ}
    (ht : 1 < 32 * (t:ℝ) * scale k m) (i : ℕ) :
    weight k m t i * rate c t ≤ ((k:ℝ)+1) * exp 64 * rate (c/2) t := by
  have hk := w.horizon
  have hr := rate_pos c t
  have hu := log_le_log (by positivity) (w.late ht)
  rw [log_pow] at hu
  norm_num at hu
  have hs := pow_le_pow_left₀ (log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)) hu 2
  have h : 64 * radius c ^ 2 * log k ^ 2 ≤ c/2 * log (2+(t:ℝ))^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (radius c)),
      mul_le_mul_of_nonneg_right (radius_cost w.positive) (sq_nonneg (log (2+(t:ℝ))))]
  refine (mul_le_mul_of_nonneg_right ((weight_bounds _ _ _ _).2.trans
    (inverse_mass hk w.small)) hr.le).trans ?_
  rw [mul_assoc,mul_assoc _ (exp 64)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold rate
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [w.exponent,h]

end Collatz.Profile.Given
