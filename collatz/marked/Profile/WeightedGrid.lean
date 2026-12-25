import Profile.Hybrid

/-!
# Adjusting a proposal after conditioning

At cut t+d, both laws assign their provisional words the same final
weight g_{t+d}. This multiplier depends only on the last recorded count,
so it is visible to the grid estimate. We bound it *on length t+d words*
before evaluating the test. The payment lemma handles both early cuts
and cuts at which only the crude bound by 1/π_k(m) is available.

The two denominators differ. The constant test gives the necessary
estimate of their difference without any pointwise comparison of the
tree continuation probabilities.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open MathFind.Bridge Collatz.Profile.Finite

variable {k m t d : ℕ} {A B c : ℝ} {x : ℤ}

/-- All weights are finite. The upper bound may be large at late
cuts, where the original grid comparison is correspondingly accurate. -/
theorem weighted_grid (w : Window c k m) (ht : t ≤ k) {F : Word → ℝ} (hf : Grid d t F) :
    Grid d t (fun u => mark k m t F u / (cost c * rate (c/4) t / rate c t)) := by
  have hp := cost_pos c
  have hr := rate_pos c t
  have hs := rate_pos (c/4) t
  have h : 0 < cost c * rate (c/4) t / rate c t := by positivity
  constructor
  · intro u hu
    have hu' : ones u ≤ t := (High.ones_le_length _).trans (show u.length = t from hu).le
    rw [abs_div,abs_of_pos h,div_le_one h,mark,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf.bound u hu)).trans
      ((le_div_iff₀ hr).mpr (w.paid ht _ hu').1)
  · intro u v hu hv he
    have ht' := he t le_rfl (by simp)
    rw [List.take_of_length_le (show u.length = t from hu).le,
      List.take_of_length_le (show v.length = t from hv).le] at ht'
    rw [mark,mark,ht',hf.same u v hu hv he]

/-- Pull a nonzero common divisor out of the expectation of the
test, including when a fresh suffix has been appended. -/
private theorem divide_test (P : Form Word) (G : Word → ℝ) (z : ℝ) :
    P (fun u => G u / z) = P G / z ∧
    P (fresh d (fun u => G u / z)) = P (fresh d G) / z := by
  have he : fresh d (fun u => G u / z) = fun v => z⁻¹ * fresh d G v := by
    funext v
    simp only [fresh,div_eq_inv_mul,avg_mul]
  rw [he,scalar]
  simp only [div_eq_inv_mul,scalar,and_self]

/-- The arithmetic comparison with the completion factor inserted.
Only the numerator is being compared at this point. -/
theorem Inputs.weighted (p : Inputs d A B c) (w : Window c k m) (ht : t+d ≤ k)
    (hx : ¬3 ∣ x) {F : Word → ℝ} (hf : Grid d (t+d) F) :
    |tree t x (fresh d (mark k m (t+d) F)) - tree (t+d) x (mark k m (t+d) F)| ≤
      B * price c d * rate (c/4) t := by
  let z := cost c * rate (c/4) (t+d) / rate c (t+d)
  have hz : 0 < z := div_pos (mul_pos (cost_pos _) (rate_pos _ _)) (rate_pos _ _)
  have hu := p.block t x hx _ (weighted_grid w ht hf)
  rw [(divide_test (d:=d) _ _ _).2,(divide_test (d:=d) _ _ _).1,← sub_div,
    abs_div,abs_of_pos hz,div_le_iff₀ hz] at hu
  have h := charge p.positive zero_le_one t d
  rw [mul_one,mul_one] at h
  refine hu.trans ?_
  rw [mul_assoc B,mul_comm (rate _ _),mul_assoc B]
  exact mul_le_mul_of_nonneg_left h p.right.le

/-- After normalization the grid distance is still rapidly decreasing.
On the later side the first law is a probability, so its average
of F has absolute value at most one. The earlier mass is at least 1/2. -/
theorem Inputs.compare_grid (p : Inputs d A B c) (w : Safe c k m) (ht : t+d ≤ k)
    (hx : ¬3 ∣ x) {F : Word → ℝ} (hf : Grid d (t+d) F) :
    |proposed k m t d x F - firstLaw k m (t+d) x F| ≤
      4 * B * price c d * rate (c/4) t := by
  have ht' : t ≤ k := by omega
  have hp := w.ratio_pos ht' hx
  have hq := w.ratio_pos ht hx
  have he := p.weighted w.toWindow ht hx (F:=1)
    ⟨fun _ _ => by norm_num,fun _ _ _ _ _ => rfl⟩
  rw [fresh_mass ht,ratio_eq,ratio_eq] at he
  have hu := law_abs (w.laws ht hx).1 F hf.bound
  -- Multiply the difference by the old mass. Subtraction leaves
  -- the difference of the numerators plus the normalization error.
  have hi : (proposed k m t d x F - firstLaw k m (t+d) x F) * ratio k m t x =
      (tree t x (fresh d (mark k m (t+d) F)) - tree (t+d) x (mark k m (t+d) F)) -
      firstLaw k m (t+d) x F * (ratio k m t x - ratio k m (t+d) x) := by
    have hs : firstLaw k m (t+d) x F * ratio k m (t+d) x = tree (t+d) x (mark k m (t+d) F) :=
      div_mul_cancel₀ _ hq.ne'
    rw [sub_mul,proposed,div_mul_cancel₀ _ hp.ne',mul_sub,hs]
    ring
  have hl := congrArg abs hi
  rw [abs_mul,abs_of_pos hp] at hl
  have hv := hl.trans_le (abs_sub _ _)
  rw [abs_mul] at hv
  have hb := p.weighted w.toWindow ht hx hf
  have h₁ := mul_le_of_le_one_left (abs_nonneg (ratio k m t x - ratio k m (t+d) x)) hu
  have h₂ := mul_le_mul_of_nonneg_left (w.lower t ht' x hx)
    (abs_nonneg (proposed k m t d x F - firstLaw k m (t+d) x F))
  linarith only [hv,hb,he,h₁,h₂]

end Collatz.Profile.Given
