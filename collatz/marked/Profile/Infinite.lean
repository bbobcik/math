import Profile.Windows

/-!
# An infinite coupling with eventual agreement of block totals

Choose finite horizons divisible by the block length. The grid now
always starts at zero. Compactness gives a single probability measure
on pairs of infinite sequences after restriction to a subsequence.
Neither the finite laws nor the matchings have to be nested.

A discrepancy larger than a specified threshold has a finite witness.
So does a block ending beyond a given time with unequal totals. Both
estimates therefore pass to the limit by the finite-window argument.
Letting the second threshold tend to infinity proves almost sure
eventual agreement, without any independence of failure events.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge MeasureTheory Filter Real
open scoped Classical Topology

/-- Count ones in the half-open interval of indices [0,j). -/
def running (j : ℕ) (u : ℕ → Bool) : ℕ := (initial j u).count true

/-- The d positions ending at cut j, for j ≥ d. Use signed arithmetic
to make cancellation across the two paths transparent. -/
def blockTotal (d j : ℕ) (u : ℕ → Bool) : ℤ :=
  (running j u : ℤ) - running (j-d) u

/-- Cutting a list twice at decreasing lengths is the same as cutting
once. This also applies to lists extracted from infinite sequences. -/
theorem take_initial (u : ℕ → Bool) {i j : ℕ} (h : i ≤ j) :
    (initial j u).take i = initial i u := by
  apply List.ext_getElem (by simp [initial,min_eq_left h])
  intro a _ _
  simp [initial,List.getElem_take]

/-- At each time the discrepancy is observed on the two prefixes
ending there. The strict comparison uses the floor rule of the finite
table theorem, including integer thresholds. -/
theorem WindowLimit.excursion {x : ℤ} {t : ℕ → ℕ} {J : ℕ → Finite.Form Pair}
    {μ : ProbabilityMeasure Streams} (h : WindowLimit x t J μ)
    {u B : ℝ} (hu : 0 ≤ u) (hb : ∀ n, J n (event (t n) ⌊u⌋₊) ≤ B) :
    prob μ {a | ∃ j, u < |(running j a.1 : ℝ) - running j a.2|} ≤ B := by
  let E := fun _ : ℕ => {p : Pair | u < |(p.1.count true : ℝ) - p.2.count true|}
  apply h.any_time E
  intro n
  have he : seen E (t n) = event (t n) ⌊u⌋₊ := by
    funext p
    simp only [seen,event,apart,bit_count,real_cut _ _ hu,E,takePair,Set.mem_ofPred_eq]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [he]
  exact hb n

/-- A late unequal block, expressed solely in terms of its two
prefixes at the right cut. The left cut j−d is also available there. -/
def changed (d v j : ℕ) : Set Pair :=
  {p | d ∣ j ∧ d ≤ j ∧ v < j ∧ gap p (j-d) ≠ gap p j}

/-- For aligned horizons every absolute cut on the infinite grid is
also a cut on the finite grid, which was indexed from the right. -/
theorem seen_change {d k : ℕ} (hk : d ∣ k) (v : ℕ) (p : Pair) :
    seen (changed d v) k p ≤ gridEvent d k v p := by
  unfold seen gridEvent
  split
  next h =>
    obtain ⟨j,hj,hdiv,hb,hl,hne⟩ := h
    -- Taking j bits preserves both gaps used in the test at j.
    simp only [gap,takePair,List.take_take,min_self,min_eq_left (Nat.sub_le j d)] at hne
    have hw : ∃ j ≤ k, d ∣ k-j ∧ gridBad d v p j :=
      ⟨j,hj,Nat.dvd_sub hk hdiv,Or.inr ⟨hb,hl,hne⟩⟩
    rw [ite_eq_left hw]
  next => split <;> norm_num

/-- The equality described by a constant signed gap is exactly equality
of the two counts in the intervening block. It says nothing about the
relative order of successes inside the block. -/
theorem changed_iff (d v j : ℕ) (a : Streams) :
    restrictPair j a ∈ changed d v j ↔
      d ∣ j ∧ d ≤ j ∧ v < j ∧ blockTotal d j a.1 ≠ blockTotal d j a.2 := by
  simp only [changed,Set.mem_ofPred_eq,gap,restrictPair,bit_count,
    take_initial _ (Nat.sub_le j d),take_initial _ le_rfl,blockTotal,running]
  omega

/-- Every finite prefix of the first stream is legal almost surely.
The exceptional null set can be chosen once for the entire path.
We exclude every illegal finite word at once by countability. -/
theorem legal_almost_surely {x : ℤ} {μ : ProbabilityMeasure Streams}
    (h : ∀ w : Word, prob μ {a | initial w.length a.1 = w} = prefixMass x w) :
    ∀ᵐ a ∂(μ : Measure Streams), ∀ j, legal x (initial j a.1) := by
  have hw : ∀ᵐ a ∂(μ : Measure Streams), ∀ w : Word,
      initial w.length a.1 = w → legal x w := by
    rw [ae_all_iff]
    intro w
    by_cases hl : legal x w
    · exact .of_forall fun _ _ => hl
    have he := h w
    rw [prefixMass,ite_eq_right hl,prob,measureReal_eq_zero_iff] at he
    apply ae_iff.mpr
    exact measure_mono_null (fun a ha => by simpa [hl] using ha) he
  filter_upwards [hw] with a ha
  exact fun j => ha _ (by simp [initial])

/-- For one already chosen infinite joint law, the probability of
unequal increments arbitrarily late is bounded by every finite tail
bound. The actual last exceptional cut can depend on the sampled pair. -/
theorem WindowLimit.agreement {x : ℤ} {t : ℕ → ℕ} {J : ℕ → Finite.Form Pair}
    {μ : ProbabilityMeasure Streams} (h : WindowLimit x t J μ)
    {d : ℕ} (hd : ∀ n, d ∣ t n) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ n u, 2*d ≤ u → J n (gridEvent d (t n) (u-d)) ≤ C * rate c u) :
    ∀ᵐ a ∂(μ : Measure Streams), ∃ N : ℕ, ∀ j : ℕ, N < j → d ∣ j →
      blockTotal d j a.1 = blockTotal d j a.2 := by
  let F := {a : Streams | ¬ ∃ N : ℕ, ∀ j : ℕ, N < j → d ∣ j →
    blockTotal d j a.1 = blockTotal d j a.2}
  have hz : Tendsto (fun u => C * rate c u) atTop (𝓝 0) := by
    simpa using (rate_zero hc).const_mul C
  have he : prob μ F ≤ 0 := by
    apply ge_of_tendsto hz
    filter_upwards [eventually_ge_atTop (2*d)] with u hu
    -- It suffices to find one disagreement after u. This is stronger
    -- than the required cutoff u−d, and ensures the block is complete.
    have hi : F ⊆ {a | ∃ j, restrictPair j a ∈ changed d (u-d) j} := by
      intro a ha
      by_contra ht
      apply ha
      refine ⟨u,fun j hj hjd => ?_⟩
      by_contra hn
      exact ht ⟨j,(changed_iff _ _ _ a).mpr ⟨hjd,by omega,by omega,hn⟩⟩
    refine (measureReal_mono (μ:=(μ : Measure Streams)) hi).trans (h.any_time _ ?_)
    intro n
    exact ((h.joint n).pos.mono (fun p _ => seen_change (hd n) _ p)).trans (hb n u hu)
  exact ae_iff.mpr ((measureReal_eq_zero_iff (μ:=(μ : Measure Streams)) (s:=F)).mp
    (le_antisymm he measureReal_nonneg))

/-- The infinite path law, specified by all finite cylinder probabilities.
The two marginals, real-threshold bound over all times and almost sure
agreement of all sufficiently late block totals hold for one probability
measure. The first marginal uses the profile at the last vertex of each
legal prefix, in contrast to the uniform law at its own finite depth. -/
theorem infinite_coupling :
    let d := (2:ℕ)^60
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : ℤ, ¬3 ∣ x →
      ∃ μ : ProbabilityMeasure Streams,
        (∀ w : Word, prob μ {a | initial w.length a.1 = w} = prefixMass x w) ∧
        (∀ w : Word, prob μ {a | initial w.length a.2 = w} =
          (3/4:ℝ)^w.count false * (1/4:ℝ)^w.count true) ∧
        (∀ᵐ a ∂(μ : Measure Streams), ∀ j, legal x (initial j a.1)) ∧
        (∀ u : ℝ, 0 ≤ u → prob μ {a | ∃ j, u < |(running j a.1 : ℝ) - running j a.2|} ≤
          C * exp (-(c * log (2+u)^2))) ∧
        (∀ᵐ a ∂(μ : Measure Streams), ∃ N : ℕ, ∀ j : ℕ, N < j → d ∣ j →
          blockTotal d j a.1 = blockTotal d j a.2) := by
  let d := (2:ℕ)^60
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨C,c,hC,hc,h⟩ := late_agreement
  refine ⟨C,c/4,hC,by positivity,?_⟩
  intro x hx
  -- The sequence uses every multiple of d, including zero. The choice
  -- is made only once per depth and is independent of every test.
  choose J hj hb using fun n : ℕ => h (d*n) x hx
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq (fun n => streamLaw (hj n))
  let t := fun n => d * φ n
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (φ n) hd) hφ.tendsto_atTop
  have hw : WindowLimit x t (J ∘ φ) μ := ⟨ht,fun n => hj (φ n),hμ⟩
  refine ⟨μ,hw.tree hx,hw.trials,legal_almost_surely (hw.tree hx),?_,
    hw.agreement (fun n => dvd_mul_right _ _) hc
    (fun n u hu => (hb (φ n) u).2 hu)⟩
  intro u hu
  rw [← neg_mul]
  exact hw.excursion hu fun n => ((hb (φ n) ⌊u⌋₊).1).trans
    (mul_le_mul_of_nonneg_left (real_rate hu hc) hC.le)

end Collatz.Profile
