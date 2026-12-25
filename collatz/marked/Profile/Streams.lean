import Profile.Prefix
import Profile.Table
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Put all finite couplings on the same compact space

An infinite sample is a pair of binary sequences. A finite sample of
length k gives such a pair by filling every later position with false.
This arbitrary padding will disappear because we only pass to a limit
on events depending on a fixed number of initial bits.

The probability measures on the compact space of pairs are compact
for weak convergence. We will take just one subsequence of measures,
before fixing any event or error threshold. The events we need first
are both open and closed, so weak convergence gives actual convergence
of their probabilities. Countable unions will be handled afterwards.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge MathFind.Signed MeasureTheory Filter
open scoped Classical Topology

/-- Two infinite bit strings indexed from zero. The first is read
from the root of the tree, the second is the comparison sequence. -/
abbrev Streams := (ℕ → Bool) × (ℕ → Bool)

/-- Retain the indices 0 through t−1, in their original order. -/
def initial (t : ℕ) (u : ℕ → Bool) : Word :=
  List.ofFn fun i : Fin t => u i.val

/-- The first t bits of both coordinates, as a pair of finite words. -/
def restrictPair (t : ℕ) (a : Streams) : Pair :=
  (initial t a.1, initial t a.2)

/-- The chosen filler bit affects only positions outside the word. -/
def pad (w : Word) (i : ℕ) : Bool := w.getD i false

/-- The embedding used for both coordinates of a finite table. -/
def padPair (p : Pair) : Streams := (pad p.1, pad p.2)

/-- Cutting a padded sample at an earlier time cannot see any filler.
The boundary t = length is included, as is the empty word. -/
theorem initial_pad {w : Word} {t : ℕ} (ht : t ≤ w.length) :
    initial t (pad w) = w.take t := by
  apply List.ext_getElem (by simp [initial,min_eq_left ht])
  intro i hi _
  have hit : i < t := by simpa [initial] using hi
  simp [initial,List.getElem_take,pad,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hit.trans_le ht)]

/-- Every condition on a finite prefix is a clopen event. We factor the
restriction through a pair of finite discrete function spaces. No
topology on the variable-length word type is required. -/
theorem prefix_clopen (t : ℕ) (s : Set Pair) : IsClopen (restrictPair t ⁻¹' s) := by
  let f : Streams → (Fin t → Bool) × (Fin t → Bool) :=
    fun a => (fun i => a.1 i.val, fun i => a.2 i.val)
  let g : (Fin t → Bool) × (Fin t → Bool) → Pair :=
    fun a => (List.ofFn a.1, List.ofFn a.2)
  have hc : Continuous f :=
    (continuous_pi fun i => (continuous_apply i.val).comp continuous_fst).prodMk
      (continuous_pi fun i => (continuous_apply i.val).comp continuous_snd)
  exact (isClopen_discrete (g ⁻¹' s)).preimage hc

/-- Place the mass of each entry at its padded pair. The sums traverse
only words of the given length. The resulting measure is countably
additive because it is a finite sum of multiples of point masses. -/
def embedded (k : ℕ) (J : Finite.Form Pair) : Measure Streams :=
  ∑ p ∈ words k ×ˢ words k, ENNReal.ofReal (J (point p)) • Measure.dirac (padPair p)

variable {k : ℕ} {x : ℤ} {J : Finite.Form Pair}

/-- Passage from a real test integral to the corresponding event.
Nonnegativity of each term is needed before converting the sum to
the extended nonnegative reals used by the measure library. -/
theorem embedded_apply (hj : Joint k x J) (E : Set Streams) :
    embedded k J E = ENNReal.ofReal (J (fun p => if padPair p ∈ E then 1 else 0)) := by
  have hs : ∀ p ∈ space k ×ˢ space k, p ∈ words k ×ˢ words k :=
    fun _ h => Finset.mem_product.mpr ⟨words_mem.mpr h.1,words_mem.mpr h.2⟩
  have hp (p : Pair) : 0 ≤ J (point p) :=
    hj.pos _ (by intro a _; unfold point; split <;> norm_num)
  rw [embedded,sum_apply,atomic hj.pos _ hs,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases h : padPair p ∈ E <;> simp [Measure.dirac_apply,
      Set.indicator,h]
  · intro p _
    exact mul_nonneg (hp p) (by split <;> norm_num)

/-- A finite joint law becomes a probability measure on the sequence
space. Normalization follows already from its trial marginal. -/
def streamLaw (hj : Joint k x J) : ProbabilityMeasure Streams :=
  ⟨embedded k J, ⟨by
    rw [embedded_apply hj]
    have h : J 1 = 1 := (hj.right 1).trans (trials_law _).unit
    simp only [Set.mem_univ,↓reduceIte]
    change ENNReal.ofReal (J 1) = 1
    rw [h,ENNReal.ofReal_one]⟩⟩

/-- Probability as a real number. This permits exactly the same error
estimates and constants as for the original finite real-valued forms. -/
def prob (μ : ProbabilityMeasure Streams) (E : Set Streams) : ℝ :=
  (μ : Measure Streams).real E

/-- Direct evaluation of a padded law on any set. Only finitely many
atoms are involved. In particular the padding convention can be
eliminated pointwise on the support of the original joint law. -/
theorem prob_stream (hj : Joint k x J) (E : Set Streams) :
    prob (streamLaw hj) E = J (fun p => if padPair p ∈ E then 1 else 0) := by
  change (embedded k J E).toReal = _
  rw [embedded_apply hj, ENNReal.toReal_ofReal]
  exact hj.pos _ (by intro p _; split <;> norm_num)

/-- Continuity of probabilities on clopen events, by the portmanteau
theorem. The limit cannot assign any mass to the empty boundary. -/
theorem prob_limit {a : ℕ → ProbabilityMeasure Streams} {μ : ProbabilityMeasure Streams}
    (h : Tendsto a atTop (𝓝 μ)) {E : Set Streams} (hE : IsClopen E) :
    Tendsto (fun n => prob (a n) E) atTop (𝓝 (prob μ E)) := by
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hE
  simpa only [ProbabilityMeasure.coeFn_def,ENNReal.coe_toNNReal_eq_toReal,prob,Measure.real]
    using NNReal.tendsto_coe.mpr ht

/-- The limit over increasing finite observation windows can be taken
after the limit in law. The events in the union need not be clopen. -/
theorem prob_union (μ : ProbabilityMeasure Streams) {E : ℕ → Set Streams}
    (hm : Monotone E) {B : ℝ} (h : ∀ n, prob μ (E n) ≤ B) :
    prob μ (⋃ n, E n) ≤ B := by
  have hu := tendsto_measure_iUnion_atTop (μ:=(μ : Measure Streams)) hm
  exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu)
    (.of_forall h)

end Collatz.Profile
