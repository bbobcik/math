module

public import Interchange.Uniform

/-! The two endings must be fixed before requesting a smaller
tolerance on normalized entrance heights. A finite list of candidate
pairs suffices to extract a single pair along unbounded waits. -/
@[expose] public section
namespace Collatz.Interchange

/-- An abstract finite list, never evaluated at the bounds of the
construction. Words of all lengths up to the cap occur. -/
def words : ℕ → List Word
  | 0 => [[]]
  | k+1 => [] :: ((words k).map (false :: ·) ++ (words k).map (true :: ·))

theorem mem_words {w : Word} {k : ℕ} (h : w.length ≤ k) : w ∈ words k := by
  induction k generalizing w with
  | zero =>
    have e : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [e]; exact List.mem_cons_self ..
  | succ k ih =>
    cases w with
    | nil => exact List.mem_cons_self ..
    | cons b w =>
      have t := ih (w := w) (by simpa using h)
      cases b <;> simp [words,t]

private theorem recurring {α : Type} (l : List α) (P : α → ℕ → Prop)
    (h : ∀ M, ∃ a ∈ l, ∃ L ≥ M, P a L) : ∃ a, ∀ M, ∃ L ≥ M, P a L := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases keep : ∀ M, ∃ L ≥ M, P a L
    · exact ⟨a,keep⟩
    push Not at keep
    obtain ⟨m,hm⟩ := keep
    apply ih
    intro M
    obtain ⟨b,hb,L,le,v⟩ := h (max m M)
    rcases List.mem_cons.mp hb with rfl|e
    · exact False.elim (hm L (le_trans (le_max_left _ _) le) v)
    · exact ⟨b,e,L,le_trans (le_max_right _ _) le,v⟩

/-- Passing to the subsequence retains any additional property P of
the chosen wait and endings, including uniform estimates on all lifts. -/
theorem fixed_pair {R F : ℕ} {P : Word → Word → ℕ → Prop}
    (h : ∀ M, ∃ L ≥ M, ∃ w v, limited R F w ∧ limited R F v ∧ edit w v ∧ P w v L) :
    ∃ w v, limited R F w ∧ limited R F v ∧ edit w v ∧ ∀ M, ∃ L ≥ M, P w v L := by
  let l := words (R+F)
  have incl (w) (a : limited R F w) : w ∈ l := by
    apply mem_words
    rw [← bit_counts]
    exact Nat.add_le_add a.2.1 a.2.2
  let Q (p : Word × Word) L := limited R F p.1 ∧ limited R F p.2 ∧
    edit p.1 p.2 ∧ P p.1 p.2 L
  have all : ∀ M, ∃ p ∈ l.product l, ∃ L ≥ M, Q p L := by
    intro M
    obtain ⟨L,hL,w,v,hw,hv,e,t⟩ := h M
    exact ⟨(w,v),List.mem_product.mpr ⟨incl _ hw,incl _ hv⟩,L,hL,hw,hv,e,t⟩
  obtain ⟨⟨w,v⟩,good⟩ := recurring _ Q all
  obtain ⟨_,_,a,b,e,_⟩ := good 0
  refine ⟨w,v,a,b,e,fun M => ?_⟩
  obtain ⟨L,hL,_,_,_,t⟩ := good M
  exact ⟨L,hL,t⟩

end Collatz.Interchange
