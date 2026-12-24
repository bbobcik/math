module

public import Collatz.StationaryWords
import Mathlib.Tactic.Linarith

/-!
# Expectations of observations with finite range

Expectations of finite-valued observations on arbitrary state spaces.
Only finitely additive probabilities are needed. Taking one common
ultrafilter limit keeps all finite observation identities simultaneously.
-/

@[expose] public section
noncomputable section
namespace FiniteMean
open Set Filter Topology Finset
variable {X Y : Type}

/-- An observable with finitely many possible outputs. -/
def Simple (f : X → ℝ) := (Set.range f).Finite

/-- A constant observable needs just one possible value. -/
theorem constant (c : ℝ) : Simple (fun _ : X => c) :=
  (Set.finite_singleton c).subset (by rintro _ ⟨x, rfl⟩; rfl)

/-- An event can be averaged through its zero-one indicator. -/
theorem indicator (p : X → Prop) [DecidablePred p] :
    Simple (fun x => if p x then (1 : ℝ) else 0) := by
  apply (Set.toFinite ({0, 1} : Set ℝ)).subset
  rintro _ ⟨x, rfl⟩
  dsimp only; split <;> simp

variable {f g : X → ℝ}

/-- Changing the sample space by precomposition cannot enlarge the range. -/
theorem Simple.comp (h : Simple f) (t : Y → X) : Simple (fun y => f (t y)) :=
  Set.Finite.subset h (by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩)

/-- A binary operation on two finite ranges has only finitely many possible outputs. -/
theorem Simple.combine (h : Simple f) (k : Simple g) (op : ℝ → ℝ → ℝ) :
    Simple (fun x => op (f x) (g x)) := by
  apply ((Set.Finite.prod h k).image (fun z => op z.1 z.2)).subset
  rintro _ ⟨x, rfl⟩
  exact ⟨(f x, g x), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, rfl⟩

/-- Finite-range rewards remain admissible when accumulated. -/
theorem Simple.add (h : Simple f) (k : Simple g) : Simple (fun x => f x + g x) :=
  h.combine k (·+·)

/-- Products allow a finite-range weight to select or reweight an observable. -/
theorem Simple.mul (h : Simple f) (k : Simple g) : Simple (fun x => f x * g x) :=
  h.combine k (·*·)

/-- Accumulate a finite family of observations without leaving the domain of the mean. -/
theorem simple_sum (s : Finset Y) {a : Y → X → ℝ} (h : ∀ i, Simple (a i)) :
    Simple (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (X := X) 0
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

/-- Enclose all outcomes in one closed interval for compactness arguments. -/
theorem Simple.bounds (h : Simple f) : ∃ a b : ℝ, ∀ x, f x ∈ Set.Icc a b := by
  obtain ⟨a, ha⟩ := Set.Finite.bddBelow h
  obtain ⟨b, hb⟩ := Set.Finite.bddAbove h
  exact ⟨a, b, fun x => ⟨ha (mem_range_self x), hb (mem_range_self x)⟩⟩

/-- A functional on observables whose probability laws will be required on finite ranges. -/
abbrev Mean (X : Type) := (X → ℝ) → ℝ

/-- Only simple functions are tested. Values elsewhere carry no information. -/
structure Prob (μ : Mean X) : Prop where
  /-- Constants retain their value, in particular the total mass is one. -/
  const (c : ℝ) : μ (fun _ => c) = c
  /-- Pointwise comparison is needed only for finite-range observations. -/
  mono {f g : X → ℝ} : Simple f → Simple g → (∀ x, f x ≤ g x) → μ f ≤ μ g
  /-- Expectations add on the finite-range domain. -/
  add {f g : X → ℝ} : Simple f → Simple g → μ (fun x => f x + g x) = μ f + μ g
  /-- Scaling an observation scales its expectation. -/
  scale (c : ℝ) {f : X → ℝ} : Simple f → μ (fun x => c * f x) = c * μ f

variable {μ : Mean X}

/-- Move a finite sum of admissible observations through expectation. -/
theorem Prob.sum (h : Prob μ) (s : Finset Y) {a : Y → X → ℝ} (ha : ∀ i, Simple (a i)) :
    μ (fun x => ∑ i ∈ s, a i x) = ∑ i ∈ s, μ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.const]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [h.add (ha i) (simple_sum s ha), ih]

/-- Pointwise bounds survive averaging by comparison with constants. -/
theorem Prob.bound (h : Prob μ) (hf : Simple f) {a b : ℝ} (hfb : ∀ x, f x ∈ Set.Icc a b) :
    μ f ∈ Set.Icc a b := by
  exact ⟨(h.const a).symm.le.trans (h.mono (constant _) hf fun x => (hfb x).1),
    (h.mono hf (constant _) fun x => (hfb x).2).trans_eq (h.const b)⟩

/-- Evaluate at a single state. -/
theorem point (x : X) : Prob (fun f => f x) :=
  ⟨fun _ => rfl, fun _ _ h => h x, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- All simple observables have limits along the same refinement,
even if there are uncountably many of them. -/
theorem compact {ι : Type} {L : Filter ι} [L.NeBot] {u : ι → Mean X}
    (hu : ∀ᶠ i in L, Prob (u i)) :
    ∃ (M : Filter ι) (ν : Mean X), M.NeBot ∧ M ≤ L ∧ Prob ν ∧
      ∀ f, Simple f → Tendsto (fun i => u i f) M (𝓝 (ν f)) := by
  let M := Ultrafilter.of L
  have sub : (M : Filter ι) ≤ L := Ultrafilter.of_le L
  have ok := hu.filter_mono sub
  -- The same ultrafilter gives compatible limits for all finite-range observations.
  let ν : Mean X := fun f => limUnder (M : Filter ι) (fun i => u i f)
  have lim (f) (hf : Simple f) : Tendsto (fun i => u i f) (M : Filter ι) (𝓝 (ν f)) := by
    obtain ⟨a, b, h⟩ := hf.bounds
    have le : (↑(M.map (fun i => u i f)) : Filter ℝ) ≤ 𝓟 (Set.Icc a b) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact ok.mono fun _ p => p.bound hf h
    obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds _ le
    have t : Tendsto (fun i => u i f) (M : Filter ι) (𝓝 v) := by
      rw [Ultrafilter.coe_map] at hv
      exact hv
    unfold ν
    rwa [t.limUnder_eq]
  refine ⟨M, ν, inferInstance, sub, ?_, lim⟩
  constructor
  · intro c
    exact tendsto_nhds_unique (lim _ (constant c))
      (tendsto_const_nhds.congr' (ok.mono fun _ h => (h.const c).symm))
  · intro f g hf hg le
    exact le_of_tendsto_of_tendsto (lim _ hf) (lim _ hg) (ok.mono fun _ h => h.mono hf hg le)
  · intro f g hf hg
    exact tendsto_nhds_unique (lim _ (hf.add hg))
      (((lim _ hf).add (lim _ hg)).congr' (ok.mono fun _ h => (h.add hf hg).symm))
  intro c f hf
  exact tendsto_nhds_unique (lim _ ((constant c).mul hf))
    ((lim _ hf).const_mul c |>.congr' (ok.mono fun _ h => (h.scale c hf).symm))

end FiniteMean
