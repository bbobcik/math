module

public import Collatz.InverseTree

/-! Count overlapping word occurrences by their starting positions. The
empty word is counted once at each position strictly inside the text, not at
the position after its end. -/

@[expose] public section
namespace Collatz.InverseTree

/-- The number of positions in `b` at which `u` begins, allowing overlaps. -/
def hits {α : Type} [DecidableEq α] (u : List α) : List α → ℕ
  | [] => 0
  | a::b => (if u <+: a::b then 1 else 0) + hits u b

/-- The empty word begins at every counted position. -/
theorem hits_nil {α : Type} [DecidableEq α] (b : List α) : hits [] b = b.length := by
  induction b with
  | nil => rfl
  | cons a b ih => simp [hits, ih, Nat.add_comm]

/-- Count a possible match at the first position and then the remaining ones. -/
theorem hits_cons {α : Type} [DecidableEq α] (u : List α) (a : α) (b : List α) :
    hits u (a::b) = (if u <+: a::b then 1 else 0) + hits u b := rfl

/-- The recursive count is the sum of match indicators over all starts. -/
theorem hits_sum {α : Type} [DecidableEq α] (u b : List α) :
    hits u b = ∑ i ∈ Finset.range b.length, if u <+: b.drop i then 1 else 0 := by
  induction b with
  | nil => simp [hits]
  | cons a b ih =>
    rw [hits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [Nat.add_comm]

/-- No position contributes more than one occurrence. -/
theorem hits_le {α : Type} [DecidableEq α] (u b : List α) : hits u b ≤ b.length := by
  induction b with
  | nil => simp [hits]
  | cons a b ih =>
    rw [hits_cons, List.length_cons]
    split <;> omega

/-- A match of `u` at a noninitial position has exactly one preceding bit.
The two indicators at the boundaries account for the empty word convention. -/
private theorem left_identity (u b : List Bool) :
    hits (false::u) b + hits (true::u) b + (if u <+: b then 1 else 0) =
      hits u b + (if u = [] then 1 else 0) := by
  induction b with
  | nil => simp [hits]
  | cons a b ih =>
    rw [hits_cons, hits_cons, hits_cons]
    cases a <;> simp only [List.cons_prefix_cons, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and, ↓reduceIte] <;> omega

/-- Adding a preceding bit changes the count by at most one at the boundary. -/
theorem hits_left (u b : List Bool) :
    hits (false::u) b + hits (true::u) b ≤ hits u b + 1 ∧
    hits u b ≤ hits (false::u) b + hits (true::u) b + 1 := by
  have h := left_identity u b
  split at h <;> split at h <;> omega

/-- A prefix either ends at the end of the text or has one next bit. -/
private theorem prefix_split (u b : List Bool) :
    (if u <+: b then 1 else 0) =
      (if u ++ [false] <+: b then 1 else 0) +
      (if u ++ [true] <+: b then 1 else 0) + (if u = b then 1 else 0) := by
  by_cases h : u <+: b
  · obtain ⟨v, rfl⟩ := h
    cases v with
    | nil =>
      have bad (a : Bool) : ¬ u ++ [a] <+: u := by
        intro p
        have q := p.length_le
        simp only [List.length_append, List.length_cons, List.length_nil] at q
        omega
      simp [bad]
    | cons a v =>
      cases a <;> simp [List.prefix_append]
  · have h₀ : ¬ u ++ [false] <+: b := by
      intro p
      exact h ((List.prefix_append u [false]).trans p)
    have h₁ : ¬ u ++ [true] <+: b := by
      intro p
      exact h ((List.prefix_append u [true]).trans p)
    have e : u ≠ b := by intro e; subst b; exact h ⟨[], by simp⟩
    simp [h, h₀, h₁, e]

/-- A right extension loses exactly the occurrence ending at the text boundary,
except that the empty word does not count the position after the text. -/
private theorem right_identity (u b : List Bool) :
    hits u b = hits (u++[false]) b + hits (u++[true]) b +
      (if u <:+ b ∧ u ≠ [] then 1 else 0) := by
  induction b with
  | nil => simp [hits]
  | cons a b ih =>
    rw [hits_cons, hits_cons, hits_cons, ih, prefix_split]
    have boundary : (if u <:+ (a::b) ∧ u ≠ [] then 1 else 0) =
        (if u = a::b then 1 else 0) + (if u <:+ b ∧ u ≠ [] then 1 else 0) := by
      simp only [List.suffix_cons_iff]
      by_cases he : u = a::b
      · subst u
        have hn : ¬ a::b <:+ b := by
          intro h
          have q := h.length_le
          simp only [List.length_cons] at q
          omega
        simp [hn]
      · simp [he]
    omega

/-- Appending a bit changes the count by at most one at the boundary. -/
theorem hits_right (u b : List Bool) :
    hits (u++[false]) b + hits (u++[true]) b ≤ hits u b + 1 ∧
    hits u b ≤ hits (u++[false]) b + hits (u++[true]) b + 1 := by
  have h := right_identity u b
  split at h <;> omega

end Collatz.InverseTree
