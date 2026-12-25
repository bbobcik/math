import Profile.Cylinders

/-!
# Extremal Limit Conjecture

The two limits in this conjecture concern different finite objects.
At depth k we minimize or maximize the actual normalized number of
leaves. At ternary precision n+1 we do the same for the limiting
class means W n. Each family approximates the same bounded function
uniformly, so the two lower limits agree and the two upper limits agree.

We take infimum and supremum on *integer* roots. Compactness of the
ternary completion would give attainment there. We do not assume any
one integer is extremal for the limiting profile.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Filter ApplegateLagarias
open Ternary.Critical (Target W W_zero)
open scoped Topology

/-- All signed unit roots are eligible. The value 1 witnesses nonemptiness. -/
private theorem roots_nonempty (G : Target → ℝ) : (Set.range G).Nonempty :=
  ⟨_,⟨⟨1,by decide⟩,rfl⟩⟩

/-- Range of the limiting normalized count on eligible integers. -/
def values : Set ℝ := Set.range (fun t : Target => profile t.val)

/-- Endpoints of the range need only be approached. -/
theorem profile_range : BddBelow values ∧ BddAbove values := by
  obtain ⟨a,A,_,_,h⟩ := profile_bounds
  constructor
  · refine ⟨a,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (h _ x.property).1
  · refine ⟨A,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (h _ x.property).2.1

/-- The gap is genuine. The two one-trit classes have means 6/7 and 8/7,
so they force a separation without having to locate either extremizer. -/
theorem separated :
    0 < sInf values ∧ sInf values ≤ 6/7 ∧ 8/7 ≤ sSup values := by
  obtain ⟨a,_,ha,_,h⟩ := profile_bounds
  -- Class means always lie between the global endpoints. At the first trit their
  -- exact values therefore give lower bounds for the spread.
  have hb (t : Target) : sInf values ≤ W 0 t ∧ W 0 t ≤ sSup values := by
    refine class_interval 0 t _ _ ?_
    intro i
    have hm : profile (Ternary.Critical.child 0 t i).val ∈ values :=
      ⟨Ternary.Critical.child 0 t i, rfl⟩
    exact ⟨csInf_le profile_range.1 hm, le_csSup profile_range.2 hm⟩
  refine ⟨ha.trans_le (le_csInf (roots_nonempty _) ?_), ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (h _ x.property).1
  · simpa [W_zero] using (hb ⟨1,by decide⟩).1
  · simpa [W_zero] using (hb ⟨2,by decide⟩).2

/-- A common error radius survives passage to both extrema. The second
inequality for each endpoint uses *all* values of G, so this argument
allows the minimizing and maximizing roots to move. -/
theorem extrema_error (G : Target → ℝ) (e : ℝ)
    (hg : ∀ t, |G t - profile t.val| ≤ e) :
    |sInf (Set.range G) - sInf values| ≤ e ∧
    |sSup (Set.range G) - sSup values| ≤ e := by
  have h₁ (t : Target) := csInf_le profile_range.1 (show profile t.val ∈ values from ⟨t,rfl⟩)
  have h₂ (t : Target) := le_csSup profile_range.2 (show profile t.val ∈ values from ⟨t,rfl⟩)
  have lo : sInf values - e ∈ lowerBounds (Set.range G) := by
    rintro _ ⟨t,rfl⟩
    linarith only [h₁ t, (abs_le.mp (hg t)).1]
  have hi : sSup values + e ∈ upperBounds (Set.range G) := by
    rintro _ ⟨t,rfl⟩
    linarith only [h₂ t, (abs_le.mp (hg t)).2]
  -- Reverse the comparison using the bounds on the range of G just obtained. No
  -- maximizing integer for the limiting profile is assumed.
  have lo' : sInf (Set.range G) - e ≤ sInf values := by
    apply le_csInf (roots_nonempty _)
    rintro _ ⟨t,rfl⟩
    have ht := csInf_le (show BddBelow (Set.range G) from ⟨_,lo⟩) (show G t ∈ Set.range G from ⟨t,rfl⟩)
    linarith only [ht, (abs_le.mp (hg t)).2]
  have hi' : sSup values ≤ sSup (Set.range G) + e := by
    apply csSup_le (roots_nonempty _)
    rintro _ ⟨t,rfl⟩
    have ht := le_csSup (show BddAbove (Set.range G) from ⟨_,hi⟩) (show G t ∈ Set.range G from ⟨t,rfl⟩)
    linarith only [ht, (abs_le.mp (hg t)).1]
  have hl := le_csInf (roots_nonempty G) lo
  have hu := csSup_le (roots_nonempty G) hi
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Use the same limiting argument for normalized sizes and class means. -/
private theorem ends (G : ℕ → Target → ℝ) {B c : ℝ} (hc : 0 < c)
    (hg : ∀ n t, |G n t - profile t.val| ≤ B * rate c n) :
    Tendsto (fun n => sInf (Set.range (G n))) atTop (𝓝 (sInf values)) ∧
    Tendsto (fun n => sSup (Set.range (G n))) atTop (𝓝 (sSup values)) := by
  have he (n) := extrema_error (G n) _ (hg n)
  have hz : Tendsto (fun n => B * rate c n) atTop (𝓝 0) := by
    simpa using (rate_zero hc).const_mul B
  constructor
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (Real.dist_eq _ _).trans_le (he n).1) hz
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (Real.dist_eq _ _).trans_le (he n).2) hz

/-- Move the common positive normalization through the actual finite
extrema. The upstream integer extrema come with witnesses at each k. -/
theorem level_ends (k : ℕ) :
    sInf (Set.range (fun t : Target => total k t.val)) =
      (3/4:ℝ)^k * ((sInf (totals k) : ℕ) : ℝ) ∧
    sSup (Set.range (fun t : Target => total k t.val)) =
      (3/4:ℝ)^k * ((sSup (totals k) : ℕ) : ℝ) := by
  -- At a finite level the count set really does have a least and a greatest
  -- integer. This justifies using the natural-number extrema before casting.
  obtain ⟨lo,hi⟩ := extrema_attained k
  have mem (m : ℕ) (hm : m ∈ totals k) :
      (3/4:ℝ)^k * m ∈ Set.range (fun t : Target => total k t.val) := by
    obtain ⟨x,hx,rfl⟩ := hm
    exact ⟨⟨x,hx⟩,total_eq k x hx⟩
  constructor
  · refine IsLeast.csInf_eq ⟨mem _ lo.1, ?_⟩
    rintro _ ⟨t,rfl⟩
    simp only [total_eq _ _ t.property]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lo.2 ⟨_,t.property,rfl⟩))
      (by positivity)
  · refine IsGreatest.csSup_eq ⟨mem _ hi.1, ?_⟩
    rintro _ ⟨t,rfl⟩
    simp only [total_eq _ _ t.property]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hi.2 ⟨_,t.property,rfl⟩))
      (by positivity)

/-- Both equalities of the Extremal Limit Conjecture, with ordinary
limits on each side. In Applegate–Lagarias notation the index of the
class function is n+1. Positivity and strict separation are in `separated`. -/
theorem extremal_limit :
    Tendsto (fun k : ℕ => (3/4:ℝ)^k * ((sInf (totals k) : ℕ) : ℝ)) atTop (𝓝 (sInf values)) ∧
    Tendsto (fun n => sInf (Set.range (W n))) atTop (𝓝 (sInf values)) ∧
    Tendsto (fun k : ℕ => (3/4:ℝ)^k * ((sSup (totals k) : ℕ) : ℝ)) atTop (𝓝 (sSup values)) ∧
    Tendsto (fun n => sSup (Set.range (W n))) atTop (𝓝 (sSup values)) := by
  -- Apply the stability of extrema twice. The original upper and lower limits
  -- are both ordinary limits once these two comparisons hold.
  obtain ⟨_,_,_,hc,_,h⟩ := uniform_total
  obtain ⟨_,_,_,hr,hw⟩ := uniform_classes
  obtain ⟨h₁,h₂⟩ := ends (fun k t => total k t.val) hc (fun k t => h k t.val)
  obtain ⟨h₃,h₄⟩ := ends W hr hw
  exact ⟨h₁.congr' (.of_forall fun k => (level_ends k).1), h₃,
    h₂.congr' (.of_forall fun k => (level_ends k).2), h₄⟩

end Collatz.Profile
