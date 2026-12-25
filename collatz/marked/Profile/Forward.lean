import Profile.Atoms
import CPrimeStatement

/-!
# Reading a uniform word as a uniform starting integer

A count identity alone could leave open whether the same parity statistic
is being measured on both sides. Here we construct the two inverse maps.

* From an integer z, run the shortcut map k times. Write the parity of
  the *last input* first. The resulting order starts at the target.
* From a legal word, follow its instructions to its final integer.

These maps give a bijection even when an orbit repeats a vertex. The
restriction to a bin uses the ordinary number of odd inputs before time k.
Thus the forward formulation also checks the treatment of the root at
time k. It is the output and does not contribute a parity.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open ApplegateLagarias MathFind.Bridge MathFind.Signed Finset Function
open scoped Classical

/-- A true bit means that the *input* of a shortcut step was odd.
Using the remainder also covers the negative odd integers. -/
def oddBit (z : ℤ) : Bool := decide (z % 2 = 1)

/-- The last forward step is the first inverse step. Prepending its bit
makes this convention explicit without an implicit reversal in a sum. -/
def itinerary : ℕ → ℤ → Word
  | 0, _ => []
  | k+1, z => oddBit (T^[k] z) :: itinerary k z

/-- Follow the instructions from the root. The divisions below are
exact on legal words. Values on other words are never used as leaves. -/
def endpoint : ℤ → Word → ℤ
  | x, [] => x
  | x, false::w => endpoint (2*x) w
  | x, true::w => endpoint ((2*x-1)/3) w

/-- Count odd inputs directly on the forward orbit. In particular a
visit to an odd integer precisely at time k does not change this count. -/
def oddInputs (k : ℕ) (z : ℤ) : ℕ :=
  ∑ j ∈ range k, if T^[j] z % 2 = 1 then 1 else 0

/-- The order changes, but the length and total are preserved. -/
theorem itinerary_counts (k : ℕ) (z : ℤ) :
    (itinerary k z).length = k ∧ (itinerary k z).count true = oddInputs k z := by
  induction k with
  | zero => simp [itinerary,oddInputs]
  | succ k ih =>
    rw [itinerary,List.length_cons,ih.1,List.count_cons,ih.2,oddInputs,oddInputs,sum_range_succ]
    simp [oddBit]

/-- Every pruned start gives legal instructions, and following them
recovers that start. No choice of a predecessor is made in this direction. -/
theorem forward_inverse (k : ℕ) (z : ℤ) (hz : ¬3 ∣ z) :
    legal (T^[k] z) (itinerary k z) ∧ endpoint (T^[k] z) (itinerary k z) = z := by
  induction k with
  | zero => exact ⟨hz,rfl⟩
  | succ k ih =>
    have hu := iterate_preserves_unit (k+1) z hz
    rw [iterate_succ_apply'] at hu ⊢
    rw [itinerary]
    -- Only the parity of the very last input is needed here. Once the
    -- child is identified, the induction hypothesis verifies the tail.
    generalize T^[k] z = y at hu ih ⊢
    by_cases h : y % 2 = 1
    · have he : T y = (3*y+1)/2 := by simp [T,Int.even_iff,h]
      have hd : 3 ∣ 2*T y - 1 := by omega
      have hy : (2*T y - 1)/3 = y := by omega
      simp only [oddBit,h,decide_true,legal,endpoint,hy]
      exact ⟨⟨hu,hd,ih.1⟩,ih.2⟩
    · have he : T y = y/2 := by simp [T,Int.even_iff,show y%2=0 by omega]
      have hy : 2*T y = y := by omega
      simp only [oddBit,decide_eq_false h,legal,endpoint,hy]
      exact ⟨⟨hu,ih.1⟩,ih.2⟩

/-- Conversely the final integer determines the entire legal word.
The odd branch uses both divisibility and the exact quotient. -/
theorem inverse_forward (w : Word) (x : ℤ) (hw : legal x w) :
    ¬3 ∣ endpoint x w ∧ T^[w.length] (endpoint x w) = x ∧
      itinerary w.length (endpoint x w) = w := by
  induction w generalizing x with
  | nil => exact ⟨hw,rfl,rfl⟩
  | cons b w ih =>
    rw [List.length_cons,iterate_succ_apply',itinerary]
    cases b
    · obtain ⟨hu,ht,hi⟩ := ih (2*x) hw.2
      simp only [endpoint,ht,hi]
      exact ⟨hu,by simp [T],by simp [oddBit]⟩
    · obtain ⟨hu,ht,hi⟩ := ih ((2*x-1)/3) hw.2.2
      have hd := hw.2.1
      -- A legal odd inverse always has odd output, even for x < 0.
      have ho : (2*x-1)/3 % 2 = 1 := by omega
      simp only [endpoint,ht,hi]
      refine ⟨hu,?_,by simp [oddBit,ho]⟩
      simp only [T,Int.even_iff,ho,one_ne_zero,ite_false]
      omega

/-- Bijection restricted to an arbitrary total m. A level can contain
several different paths that have the same total. This proof retains all
of them, each with multiplicity one, including for k = 0 or m > k. -/
theorem bin_bijection (k : ℕ) (x : ℤ) (m : ℕ) :
    Set.BijOn (itinerary k) {z : ℤ | T^[k] z = x ∧ ¬3 ∣ z ∧ oddInputs k z = m}
      (↑((words k).filter (fun w => legal x w ∧ w.count true = m)) : Set Word) := by
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨rfl,hz,hm⟩
    exact mem_filter.mpr ⟨words_mem.mpr (itinerary_counts k z).1,
      (forward_inverse k z hz).1, (itinerary_counts k z).2.trans hm⟩
  · rintro z ⟨ht,hz,_⟩ y ⟨ht',hy,_⟩ h
    have hz' := (forward_inverse k z hz).2
    have hy' := (forward_inverse k y hy).2
    rw [ht,h] at hz'
    rw [ht'] at hy'
    exact hz'.symm.trans hy'
  · intro w hw
    obtain ⟨h,hw',hm⟩ := mem_filter.mp hw
    have hl := words_mem.mp h
    obtain ⟨hu,ht,hi⟩ := inverse_forward w x hw'
    rw [hl] at ht hi
    refine ⟨endpoint x w,⟨ht,hu,?_⟩,hi⟩
    rw [← (itinerary_counts k _).2,hi,hm]

/-- The literal forward probability. Both numerator and denominator
are cardinalities of sets of integers. This closes the translation from
the word experiment without making a probabilistic independence claim. -/
theorem bin_forward (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) (m : ℕ) :
    bin k x m =
      ({z : ℤ | T^[k] z = x ∧ ¬3 ∣ z ∧ oddInputs k z = m}.ncard : ℝ) /
        ({z : ℤ | T^[k] z = x ∧ ¬3 ∣ z}.ncard : ℝ) := by
  rw [bin_words k x hx, sum_boole, (bin_bijection k x m).ncard_eq, Set.ncard_coe_finset]
  rfl

end Collatz.Profile
