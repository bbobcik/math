module

public import Triples.Transport
import Mathlib.Tactic.Ring

/-!
# A long run inside the observed strip (Section 5)

Remove all bits below the one immediately preceding the run. The
remaining word has residue 1 or −2. Subtract the high multiple and
in the second case complement the result. The new trajectory begins
at exactly one, with all changes in the required rectangle preserved.
-/

@[expose] public section
namespace Collatz.Triples

/-- Only the lower change is needed here. There need not be a change
at the upper end of the run. -/
theorem long_residue {y : ℤ} {j g : ℕ} (p : 0 < g) (m : Mark y j)
    (flat : ∀ i, j < i → i < j+g → ¬ Mark y i) :
    ∃ A : ℤ, upper y (j-1) - 2^(g+1)*A = 1 ∨ upper y (j-1) - 2^(g+1)*A = -2 := by
  have gap : ∀ i, 0 < i → i < g → ¬ Mark (upper y j) i := fun i pos hi mark =>
    flat _ (by omega) (by omega) ((shift_mark y j pos).mp mark)
  have e := flat_low p gap
  have same : ∀ i < g, upper (upper y j) i % 2 = upper y j % 2 := by
    intro i hi
    induction i with
    | zero => simp [upper]
    | succ i ih =>
      have ne := gap (i+1) (by omega) hi
      simp only [Mark,Nat.add_sub_cancel] at ne
      exact (show upper (upper y j) (i+1) % 2 = upper (upper y j) i % 2 from
        by_contra fun h => ne ⟨by omega,h⟩).trans (ih (by omega))
  rw [same _ (by omega)] at e
  have pos := m.1
  have ne := m.2
  have bit := cut_digit y (j-1)
  rw [show j-1+1 = j by omega] at bit
  refine ⟨rounded (upper y j) g,?_⟩
  rw [pow_succ,mul_right_comm,← e]
  omega

/-- The normalized trajectory and its embedding into the original one.
In the negative case there is no rounding loss because the carry
alphabet is closed under complementation. -/
theorem long_copy {x : ℕ → ℤ} {t j g T : ℕ} (p : 0 < g) (m : Mark (x t) j)
    (flat : ∀ i, j < i → i < j+g → ¬ Mark (x t) i)
    (step : ∀ i < T, TripleStep (x (t+i)) (x (t+i+1))) :
    ∃ y : ℕ → ℤ, y 0 = 1 ∧ (∀ i < T, TripleStep (y i) (y (i+1))) ∧
      ∀ i k, k ≤ g → Mark (y i) k → Mark (x (t+i)) (j-1+k) := by
  obtain ⟨A,start⟩ := long_residue p m flat
  let z := fun i : ℕ => upper (x (t+i)) (j-1) - 2^(g+1)*(3^i*A)
  have s : ∀ i < T, TripleStep (z i) (z (i+1)) := by
    intro i hi
    unfold z
    rw [← Nat.add_assoc,pow_succ (3 : ℤ),
      show (2 : ℤ)^(g+1)*(3^i*3*A) = 3*(2^(g+1)*(3^i*A)) by ring]
    exact ((step i hi).cut _).translate
  have copy : ∀ i k, k ≤ g → Mark (z i) k → Mark (x (t+i)) (j-1+k) := by
    intro i k hk mark
    apply (shift_mark _ _ mark.1).mp
    have := (high_mark (z i) (3^i*A) (show k < g+1 by omega)).mpr mark
    simpa only [z,sub_add_cancel] using this
  rcases start with e | e
  · exact ⟨z,by simpa [z] using e,s,copy⟩
  · refine ⟨fun i => -z i-1,?_,fun i h => (s i h).complement,?_⟩
    · simp [z,e]
    · exact fun i k h a => copy i k h ((complement_mark _ _).mp a)

end Collatz.Triples
