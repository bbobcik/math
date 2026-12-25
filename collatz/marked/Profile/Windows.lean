import Profile.Streams

/-!
# Testing one limiting probability measure at every finite window

We identify the two marginals on cylinders. Then we give a general
argument for an event which has a first finite witness, such as a
discrepancy above a threshold. The limit need not give zero mass to
the boundary of this *infinite* event. Weak convergence is used only
after bounding the search for a witness by a fixed observation time.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge MeasureTheory Filter
open scoped Classical Topology

/-- Cut a pair of finite words, preserving the root-to-leaf order. -/
def takePair (j : ℕ) (p : Pair) : Pair := (p.1.take j, p.2.take j)

/-- Removing the padding is valid whenever j is no greater than the
common horizon of the two words. -/
theorem restrict_pad {j k : ℕ} {p : Pair} (hp : p ∈ space k ×ˢ space k) (hj : j ≤ k) :
    restrictPair j (padPair p) = takePair j p := by
  have ha : p.1.length = k := hp.1
  have hb : p.2.length = k := hp.2
  exact Prod.ext (initial_pad (hj.trans ha.ge)) (initial_pad (hj.trans hb.ge))

variable {x : ℤ} {t : ℕ → ℕ} {J : ℕ → Finite.Form Pair}
  {μ : ProbabilityMeasure Streams}

/-- A common sequence of finite couplings whose padded laws converge
weakly. No consistency is assumed between two finite couplings. -/
structure WindowLimit (x : ℤ) (t : ℕ → ℕ) (J : ℕ → Finite.Form Pair)
    (μ : ProbabilityMeasure Streams) : Prop where
  grows : Tendsto t atTop atTop
  joint : ∀ n, Joint (t n) x (J n)
  weak : Tendsto (fun n => streamLaw (joint n)) atTop (𝓝 μ)

/-- A finite word in the first sequence has the limiting tree weight.
The order of limits matters. The depth grows while the word stays fixed. -/
theorem WindowLimit.tree (h : WindowLimit x t J μ) (hx : ¬3 ∣ x) (w : Word) :
    prob μ {a | initial w.length a.1 = w} = prefixMass x w := by
  let E := {a : Streams | initial w.length a.1 = w}
  have he : IsClopen E := prefix_clopen w.length {p | p.1 = w}
  apply tendsto_nhds_unique_of_eventuallyEq (prob_limit h.weak he)
    ((tree_prefix w x hx).comp h.grows)
  filter_upwards [h.grows.eventually (eventually_ge_atTop w.length)] with n hn
  -- On every sufficiently long sample, testing the cylinder first
  -- and then projecting the table gives the same answer.
  rw [prob_stream]
  exact ((h.joint n).pos.congr (G:=fun p => point w (p.1.take w.length)) (by
    intro p hp
    have hu : p.1.length = t n := hp.1
    simp [E,padPair,initial_pad (hn.trans hu.ge),point])).trans
    ((h.joint n).left (fun v => point w (v.take w.length)))

/-- Product probabilities for entire initial words determine every
joint distribution of finitely many trial bits. In particular this
statement controls their order as well as their total number of ones. -/
theorem WindowLimit.trials (h : WindowLimit x t J μ) (w : Word) :
    prob μ {a | initial w.length a.2 = w} =
      (3/4:ℝ)^w.count false * (1/4:ℝ)^w.count true := by
  let E := {a : Streams | initial w.length a.2 = w}
  have he : IsClopen E := prefix_clopen w.length {p | p.2 = w}
  apply tendsto_nhds_unique_of_eventuallyEq (prob_limit h.weak he) tendsto_const_nhds
  filter_upwards [h.grows.eventually (eventually_ge_atTop w.length)] with n hn
  rw [prob_stream]
  refine Eq.trans ?_ (trials_prefix w hn)
  refine Eq.trans ?_ ((h.joint n).right (fun v => point w (v.take w.length)))
  apply (h.joint n).pos.congr
  intro p hp
  have hu : p.2.length = t n := hp.2
  simp [E,padPair,initial_pad (hn.trans hu.ge),point]

/-- Does any prefix up to length m give a witness? The last time m
itself is included, and the witness condition may depend on the time. -/
def window (E : ℕ → Set Pair) (m : ℕ) : Set Streams :=
  {a | ∃ j ≤ m, restrictPair j a ∈ E j}

/-- A bounded search is a finite union of clopen cylinders. -/
theorem window_clopen (E : ℕ → Set Pair) (m : ℕ) : IsClopen (window E m) := by
  have he : window E m = ⋃ j ∈ Finset.range (m+1), restrictPair j ⁻¹' E j := by
    ext a
    simp [window]
  rw [he]
  exact isClopen_biUnion_finset (fun j _ => prefix_clopen j (E j))

/-- The indicator used on the finite table, before padding. -/
def seen (E : ℕ → Set Pair) (k : ℕ) (p : Pair) : ℝ :=
  if ∃ j ≤ k, takePair j p ∈ E j then 1 else 0

/-- A common finite bound passes to the event of ever seeing a witness.
The finite joint laws may depend on their horizons, but the limit μ
is already fixed, even before E and B are chosen. -/
theorem WindowLimit.any_time (h : WindowLimit x t J μ)
    (E : ℕ → Set Pair) {B : ℝ} (hb : ∀ n, J n (seen E (t n)) ≤ B) :
    prob μ {a | ∃ j, restrictPair j a ∈ E j} ≤ B := by
  have hm : Monotone (window E) := by
    intro i j hij a ha
    obtain ⟨l,hl,e⟩ := ha
    exact ⟨l,hl.trans hij,e⟩
  have he : {a | ∃ j, restrictPair j a ∈ E j} = ⋃ m, window E m := by
    ext a
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨j,hj⟩ => ⟨j,j,le_rfl,hj⟩,fun ⟨_,j,_,hj⟩ => ⟨j,hj⟩⟩
  rw [he]
  apply prob_union μ hm
  intro m
  -- The order here is essential. Hold m fixed until after using weak
  -- convergence. The finite estimate can see all t n bits, hence
  -- dominates the check on the first m bits as soon as m ≤ t n.
  apply le_of_tendsto (prob_limit h.weak (window_clopen E m))
  filter_upwards [h.grows.eventually (eventually_ge_atTop m)] with n hn
  rw [prob_stream]
  refine ((h.joint n).pos.mono ?_).trans (hb n)
  intro p hp
  split
  next hw =>
    obtain ⟨j,hj,he⟩ := hw
    rw [restrict_pad hp (hj.trans hn)] at he
    exact (ite_eq_left (show ∃ j ≤ t n, takePair j p ∈ E j from
      ⟨j,hj.trans hn,he⟩)).symm.le
  next => unfold seen; split <;> norm_num

end Collatz.Profile
