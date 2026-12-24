module

public import Collatz.SelectedState
import Mathlib.Tactic.Linarith

/-!
# Stationary states for a reader

A stationary state maximizing a finite-valued reward may be chosen
so its output is extreme among all stationary gap laws. The selection
on output prefixes is what allows extremality in the larger domain.
-/

@[expose] public section
noncomputable section
namespace FiniteMean.Reader
open StationaryWords Finset Filter Topology
variable {X : Type} {B : ℕ} (R : Reader X B) {μ : Mean X} {f : X → ℝ}

/-- A stationary reader with bounded labels produces a law within the corresponding budget.
-/
theorem bounded (h : R.Fixed μ) : Bounded B (R.law μ) := by
  have d := R.restricted h
  refine ⟨d.law, fun i => d.law.2.1 _, fun s => ?_⟩
  have le (i : ℕ) : R.law μ [i] * ((i : ℝ) + 1) ≤ R.law μ [i] * B := by
    by_cases b : B ≤ i
    · simp [d.cut [i] i (by simp) b]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_of_not_ge b)
      (d.law.2.1 _).1
  refine (sum_le_sum (fun i (_ : i ∈ s) => le i)).trans ?_
  rw [← sum_mul]
  have low : ∑ i ∈ s, R.law μ [i] ≤ 1 := by
    rw [← d.law.1]
    exact sum_le_hasSum s (fun _ _ => (d.law.2.1 _).1) (d.law.2.2 []).1
  exact mul_le_of_le_one_left (by positivity) low

/-- Limits of invariant expectations preserve every simple test. -/
theorem closed {u : ℕ → Mean X} (hu : ∀ i, R.Fixed (u i)) :
    ∃ (L : Filter ℕ) (ν : Mean X), L.NeBot ∧ L ≤ atTop ∧ R.Fixed ν ∧
      ∀ g, Simple g → Tendsto (fun n => u n g) L (𝓝 (ν g)) := by
  obtain ⟨L, ν, ne, sub, h, lim⟩ := FiniteMean.compact (L := atTop) (u := u)
    (Eventually.of_forall fun i => (hu i).1)
  refine ⟨L, ν, ne, sub, ⟨h, ?_⟩, lim⟩
  intro g hg
  exact tendsto_nhds_unique (lim _ (R.simple hg))
    ((lim _ hg).congr fun i => ((hu i).2 _ hg).symm)

/-- Choose a stationary distribution attaining the largest expected reward. -/
theorem maximum (hf : Simple f) (h : R.Fixed μ) :
    ∃ ν, R.Fixed ν ∧ ∀ u, R.Fixed u → u f ≤ ν f := by
  let S : Set ℝ := {c | ∃ ν, R.Fixed ν ∧ ν f = c}
  obtain ⟨a, b, t⟩ := hf.bounds
  have compact : IsCompact S := by
    apply (isCompact_Icc (a := a) (b := b)).of_isClosed_subset
    · apply IsSeqClosed.isClosed
      intro c v hc lim
      choose u hu eq using (show ∀ i, ∃ ν, R.Fixed ν ∧ ν f = c i from hc)
      obtain ⟨L, ν, ne, sub, fixed, w⟩ := R.closed hu
      exact ⟨ν, fixed, tendsto_nhds_unique (w _ hf) ((lim.mono_left sub).congr fun i => (eq
          i).symm)⟩
    rintro _ ⟨ν, hν, rfl⟩
    exact hν.1.bound hf t
  obtain ⟨c, ⟨ν, ok, rfl⟩, max⟩ := compact.exists_isMaxOn ⟨μ f, μ, h, rfl⟩ continuousOn_id
  exact ⟨ν, ok, fun u hu => max (show u f ∈ S from ⟨u, hu, rfl⟩)⟩

/-- All observed laws attainable at a prescribed reward. -/
def level (f : X → ℝ) (c : ℝ) : Set Law :=
  {p | ∃ μ, R.Fixed μ ∧ μ f = c ∧ R.law μ = p}

/-- Fixing the expected reward cuts out a compact set of stationary distributions. -/
theorem level_compact (hf : Simple f) (c : ℝ) : IsCompact (R.level f c) := by
  apply (StationaryWords.compact B).of_isClosed_subset
  · apply IsSeqClosed.isClosed
    intro p v hp lim
    choose u hu value eq using (show ∀ i, ∃ ν, R.Fixed ν ∧ ν f = c ∧ R.law ν = p i from hp)
    obtain ⟨L, ν, ne, sub, fixed, w⟩ := R.closed hu
    refine ⟨ν, fixed, tendsto_nhds_unique (w _ hf)
      (tendsto_const_nhds.congr fun i => (value i).symm), ?_⟩
    funext a
    exact tendsto_nhds_unique (w _ (R.simple_chance a))
      (((tendsto_pi_nhds.mp lim a).mono_left sub).congr fun i => congrFun (eq i).symm a)
  rintro _ ⟨ν, h, _, rfl⟩
  exact R.bounded h

/-- A proper stationary component inherits the finite alphabet. -/
theorem component (h : R.Fixed μ) {q : Law} (hq : q ∈ domain) {t : ℝ} (ht : 0 < t)
    (dom : ∀ w, t * q w ≤ R.law μ w) : Component B (R.law μ) q t⁻¹ := by
  have d := R.restricted h
  refine ⟨d, ⟨stationary hq, ?_⟩, fun w => (le_inv_mul_iff₀ ht).mpr (dom w)⟩
  intro w i hi big
  have e := dom w
  rw [d.cut w i hi big] at e
  exact le_antisymm (nonpos_of_mul_nonpos_right e ht) ((stationary hq).2.1 w).1

/-- Both components lift at the same maximal reward. -/
theorem lift_pair (hf : Simple f) (h : R.Fixed μ)
    (max : ∀ ν, R.Fixed ν → ν f ≤ μ f) {q r : Law} (hq : q ∈ domain) (hr : r ∈ domain)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (mix : ∀ w, R.law μ w = t * q w + (1 - t) * r w) :
    q ∈ R.level f (μ f) ∧ r ∈ R.level f (μ f) := by
  have a := R.component h hq ht (fun w => (mix w).symm ▸
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht'.le) ((stationary hr).2.1 w).1))
  have b := R.component h hr (sub_pos.mpr ht') (fun w => (mix w).symm ▸
    le_add_of_nonneg_left (mul_nonneg ht.le ((stationary hq).2.1 w).1))
  obtain ⟨L, ν, ne, sub, hν, u⟩ := R.stationary_limit (R.selected_prob h.1 a)
    (le_refl (atTop : Filter ℕ))
  obtain ⟨M, η, ne', sub', hη, v⟩ := R.stationary_limit (R.selected_prob h.1 b) sub
  have tlim := (((u f hf).mono_left sub').const_mul t).add ((v f hf).const_mul (1 - t))
  have eq : μ f = t * ν f + (1 - t) * η f := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) tlim
    filter_upwards [(eventually_gt_atTop 0).filter_mono (sub'.trans sub)] with n hn
    exact (R.mix_occupation h mix hf hn).symm
  obtain ⟨x, y⟩ := ExtremeSelection.split_max ht ht' (max ν hν) (max η hη) eq
  exact ⟨⟨ν, hν, x, funext fun w => tendsto_nhds_unique (u _ (R.simple_chance w))
      ((R.selected_limit h.1 a w).mono_left sub)⟩,
    ⟨η, hη, y, funext fun w => tendsto_nhds_unique (v _ (R.simple_chance w))
      ((R.selected_limit h.1 b w).mono_left (sub'.trans sub))⟩⟩

/-- Maximize the reward, then separate distinct output laws by their
cylinder probabilities. The lifting lemma removes the reward restriction. -/
theorem extreme_max (hf : Simple f) (h : R.Fixed μ) :
    ∃ ν, R.Fixed ν ∧ Extreme domain (R.law ν) ∧ μ f ≤ ν f := by
  obtain ⟨η, ok, max⟩ := R.maximum hf h
  have ne : (R.level f (η f)).Nonempty := ⟨_, η, ok, rfl, rfl⟩
  have levels (t : ℝ) : IsCompact {p ∈ R.level f (η f) | t ≤ (0 : ℝ)} := by
    by_cases a : t ≤ 0
    · simpa [a] using R.level_compact hf (η f)
    simp [a]
  obtain ⟨p, ⟨ν, hν, value, rfl⟩, _, ext⟩ := StationaryWords.select ne (fun _ => 0) levels
    (by intros; simp)
  refine ⟨ν, hν, ?_, (max μ h).trans_eq value.symm⟩
  intro q hq r hr t ht ht' mix
  -- Lift the decomposition to states so maximality applies to each component.
  have pair := R.lift_pair hf hν (fun v hv => (max v hv).trans_eq value.symm) hq hr ht ht' mix
  rw [value] at pair
  exact ext q pair.1 r pair.2 t ht ht' mix

/-- It suffices to check a strict reward bound on stationary inputs
whose gap process is extreme in the full finite-mean domain. -/
theorem uniform_extreme (hf : Simple f) {c : ℝ}
    (cap : ∀ μ, R.Fixed μ → Extreme domain (R.law μ) → μ f < c) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, R.occupation (fun g => g x) n f < c := by
  apply R.uniform hf
  intro μ h
  obtain ⟨ν, hν, ext, le⟩ := R.extreme_max hf h
  exact le.trans_lt (cap ν hν ext)

end FiniteMean.Reader
