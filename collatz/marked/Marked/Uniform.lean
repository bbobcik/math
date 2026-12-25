import Marked.Estimates

/-!
Choose all scales before the integer root, trit, block or test. The two
branches use the same event. One retains cancellation and the other
allows an absolute value. See LICENSE-singletaps for the upstream license.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Marked
open MathFind.Bridge MathFind.Raw Finset Real Ternary.Cover
open scoped Classical

/-- A common rate for the raw error, the sum of exceptional bins and
the close event. The constants need not be numerically useful. -/
private theorem combine {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (B D E : ℝ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ d p,
      B * decay d r p + D * decay d s p + E * decay d t p ≤ K * decay d c p := by
  -- A smaller exponent decays more slowly, so every term can
  -- use this same rate. The extra one keeps the constant positive.
  let c := min r (min s t)
  refine ⟨|B| + |D| + |E| + 1, c, by positivity, by unfold c; positivity, ?_⟩
  intro d p
  have term (a u : ℝ) (hu : c ≤ u) : a * decay d u p ≤ |a| * decay d c p := by
    refine mul_le_mul (le_abs_self a) ?_ (exp_pos _).le (abs_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (sq_nonneg _))
  refine le_trans (add_le_add (add_le_add (term B r (min_le_left _ _))
    (term D s ((min_le_right _ _).trans (min_le_left _ _))))
    (term E t ((min_le_right _ _).trans (min_le_right _ _)))) ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le

/-- Uniform in the integer root, including nonunits. The test may read
all complete block counts but no positions within a block. -/
theorem signed {d k : ℕ} (hd : Settings d k) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ j h : ℕ, ∀ x : ℤ, ∀ z : Word → ℝ,
      (∀ w, |z w| ≤ 1) →
      (∀ a b, visible d ((h+1)*d) a b → z a = z b) →
      |avg ((h+1)*d) (fun w => z w * flag d j h x w)| ≤ K * decay d c (j,h) := by
  obtain ⟨H₀,σ,r,hs,hr,hbins⟩ := quantitative_bins hd
  let F := multiplier d
  let C := coefficient d
  have hC : 0 < C := coefficient_pos d
  -- Pick a gap penalty large enough to absorb the bin weights.
  let A := (|F|+1)/σ
  have ha : 0 < A := by unfold A; positivity
  have hF : F+1 ≤ A*σ := by
    unfold A
    rw [div_mul_cancel₀ _ hs.ne']
    exact add_le_add_left (le_abs_self F) _
  -- A scale needs both estimates. One pays for gaps between sections, the other
  -- for individual long sections. The two thresholds are independent of the
  -- test.
  obtain ⟨K,hK,hgap⟩ := gaps_of_visible hd.pos hC ha hF (visible_bound hd.pos hr hbins)
  obtain ⟨J,hhigh⟩ := high_sections_threshold
  let δ := c₀/8/A
  have hc := c₀_pos
  have hδ : 0 < δ := by unfold δ; positivity
  have haδ : A*δ ≤ c₀/8 := by
    unfold δ
    rw [mul_div_cancel₀ _ ha.ne']
  -- Start high enough for both section estimates. The last scale is
  -- fixed before asking for the prefactor B in the raw error.
  obtain ⟨L,hl,hL⟩ := choose_length hδ hs hc F
  obtain ⟨H,h0,hh,hprice⟩ := thresholds hc K (max H₀ J)
  have scales (i : ℕ) : max H₀ J ≤ H i := h0 ▸ hh.monotone (Nat.zero_le i)
  obtain ⟨B,_,hb⟩ := hbins (H L) ((le_max_left _ _).trans (scales L))
  -- The raw bin cutoff uses j−1. The factor four pays for that
  -- one-index shift also at j=0, where subtraction truncates.
  let D := 4*C
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨M,c,hM,hc',hcombine⟩ := combine hr (by positivity : 0 < 1/(2*D))
    (by positivity : 0 < c₀*σ/(2*D)) B geoCost (∑ i ∈ range L, 4*K (H i))
  refine ⟨M,c,hM,hc',?_⟩
  intro j h x z hz hv
  -- The constants have now been fixed. The separation lemma accepts the
  -- particular integer x and therefore also applies at a nonunit.
  have hg : GapInput d j h x H L (fun i => K (H i)) allowance δ c₀ A := by
    apply fixed_to_gap ha.le
    intro i _ xs hw
    exact separated_of_sections (hK (H i))
      (hgap _ ((le_max_left _ _).trans (scales i)))
      (hhigh _ ((le_max_right _ _).trans (scales (i+1))) d) hw
  -- Both contributions use exactly this cutoff and event. Using two events could
  -- leave words in neither estimate.
  let u := cutoff d j h σ D
  let E := closeEvent d ((h+1)*d) H L allowance δ u
  have split (w : Word) : z w * flag d j h x w =
      z w * mark (¬E w) * flag d j h x w + z w * mark (E w) * flag d j h x w := by
    by_cases hw : E w <;> simp [mark,hw]
  simp_rw [split]
  rw [avg_add]
  -- The absolute estimate produces an exponential in u. Replacing u by its
  -- definition puts the three errors on the same squared-log scale.
  have hi := inside haδ allowance_small (fun i => hK (H i)) hh hprice hg u z hz
  have hu : -(c₀/2)*u = -(c₀*σ/(2*D))*(sizeLog d j h)^2 := by
    unfold u cutoff
    ring
  rw [hu] at hi
  refine (abs_add_le _ _).trans ((add_le_add ?_ hi).trans (hcombine d (j,h)))
  exact outside (j:=j) (h:=h) (H:=H) allowance_small hδ hl hL hs hC hb x z hz hv

/-- Explicit upstream block length and auxiliary parameter. -/
theorem block_settings : Settings (2^60) 48 :=
  settings_scaled 48 60 (by norm_num) (by norm_num) (by norm_num)
    entropy_large (by norm_num [reserve])

end Collatz.Marked
