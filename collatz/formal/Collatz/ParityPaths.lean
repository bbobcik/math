module

public import Collatz.WeightedTree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Backward parity words of the pruned tree. `false` doubles the current
root and `true` takes the legal odd parent. Words are ordered from root
to leaf and have exactly one Boolean for each individual tick. -/

@[expose] public section
namespace Collatz.InverseTree
open Finset

/-- The finite set of backward branch words at the given depth. -/
def paths : ℕ → ℕ → Finset (List Bool)
  | 0, _ => {[]}
  | k+1, z => (paths k (2*z)).image (false :: ·) ∪
      if legal z then (paths k (oddParent z)).image (true :: ·) else ∅

/-- The empty word is the unique zero-tick history. -/
theorem paths_zero (z : ℕ) : paths 0 z = {[]} := rfl

/-- Prefix each child's words by its corresponding branch. -/
theorem paths_succ (k z : ℕ) : paths (k+1) z =
    (paths k (2*z)).image (false :: ·) ∪
      if legal z then (paths k (oddParent z)).image (true :: ·) else ∅ := rfl

/-- The first bit determines which child supplies the rest of the history. -/
theorem mem_false (k z : ℕ) (b : List Bool) :
    false::b ∈ paths (k+1) z ↔ b ∈ paths k (2*z) := by
  by_cases h : legal z <;> simp [paths,h]

/-- A true first bit also requires the odd branch to be legal. -/
theorem mem_true (k z : ℕ) (b : List Bool) :
    true::b ∈ paths (k+1) z ↔ legal z ∧ b ∈ paths k (oddParent z) := by
  by_cases h : legal z <;> simp [paths,h]

/-- Every member records precisely the prescribed number of ticks. -/
theorem length_of_mem_paths {b : List Bool} {k z : ℕ} (h : b ∈ paths k z) :
    b.length = k := by
  induction k generalizing z b with
  | zero => simpa [paths] using h
  | succ k ih =>
    cases b with
    | nil => by_cases q : legal z <;> simp [paths,q] at h
    | cons c b =>
      cases c with
      | false => simpa using ih ((mem_false k z b).mp h)
      | true => simpa using ih ((mem_true k z b).mp h).2

/-- Disjoint first bits ensure that no two branches collapse in the set. -/
private theorem branch_disjoint (k z : ℕ) :
    Disjoint ((paths k (2*z)).image (false :: ·))
      ((paths k (oddParent z)).image (true :: ·)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  simp only [Finset.mem_image] at ha hb
  obtain ⟨u,_,rfl⟩ := ha
  obtain ⟨v,_,e⟩ := hb
  cases e

/-- The number of parity words agrees with the recursive pruned leaf count. -/
theorem card_paths (k z : ℕ) : (paths k z).card = leaves k z := by
  induction k generalizing z with
  | zero => simp [paths,leaves]
  | succ k ih =>
    rw [paths_succ,leaves]
    have even : ((paths k (2*z)).image (false :: ·)).card = (paths k (2*z)).card :=
      Finset.card_image_iff.mpr (by intro a _ b _ e; simpa using e)
    have odd : ((paths k (oddParent z)).image (true :: ·)).card =
        (paths k (oddParent z)).card :=
      Finset.card_image_iff.mpr (by intro a _ b _ e; simpa using e)
    by_cases h : legal z
    · rw [ite_eq_left h,ite_eq_left h,Finset.card_union_of_disjoint (branch_disjoint k z),even,odd,ih,ih]
    · rw [ite_eq_right h,ite_eq_right h,union_empty,even,ih,Nat.add_zero]

/-- A prefix ending at a unit has exactly the continuations from that unit. -/
theorem paths_append {i j z : ℕ} (hz : z%3 ≠ 0) :
    ∀ a ∈ paths i z, ∃ y : ℕ, y%3 ≠ 0 ∧
      ∀ b : List Bool, a ++ b ∈ paths (i+j) z ↔ b ∈ paths j y := by
  induction i generalizing z with
  | zero =>
    intro a ha
    have : a = [] := by simpa [paths] using ha
    subst a
    exact ⟨z,hz,by simp⟩
  | succ i ih =>
    intro a ha
    cases a with
    | nil => by_cases q : legal z <;> simp [paths,q] at ha
    | cons c a =>
      cases c with
      | false =>
        have hw := (mem_false i z a).mp ha
        have hu : (2*z)%3 ≠ 0 := by omega
        obtain ⟨y,hy,h⟩ := ih hu a hw
        refine ⟨y,hy,?_⟩
        intro b
        rw [show i+1+j = (i+j)+1 by omega]
        change false :: (a ++ b) ∈ paths ((i+j)+1) z ↔ _
        rw [mem_false]
        exact h b
      | true =>
        obtain ⟨legalz,hw⟩ := (mem_true i z a).mp ha
        obtain ⟨y,hy,h⟩ := ih legalz.2 a hw
        refine ⟨y,hy,?_⟩
        intro b
        rw [show i+1+j = (i+j)+1 by omega]
        change true :: (a ++ b) ∈ paths ((i+j)+1) z ↔ _
        rw [mem_true]
        simpa [legalz] using h b

/-- Every first i ticks of an (i+j)-tick word form a valid i-tick word. -/
theorem take_mem_paths {i j z : ℕ} {a : List Bool} (h : a ∈ paths (i+j) z) :
    a.take i ∈ paths i z := by
  induction i generalizing z a with
  | zero => simp [paths]
  | succ i ih =>
    cases a with
    | nil =>
      have hn : [] ∈ paths ((i+j)+1) z := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      by_cases q : legal z <;> simp [paths,q] at hn
    | cons c a =>
      cases c with
      | false =>
        apply (mem_false i z _).mpr
        apply ih
        exact (mem_false (i+j) z a).mp (by simpa [Nat.succ_add] using h)
      | true =>
        obtain ⟨leg,mem⟩ := (mem_true (i+j) z a).mp (by simpa [Nat.succ_add] using h)
        exact (mem_true i z _).mpr ⟨leg,ih mem⟩

/-- Summing a weight for each odd bit gives the tree polynomial. -/
theorem weighted_paths (w : ℝ) (k z : ℕ) :
    ∑ b ∈ paths k z, w^(b.count true) = weighted w k z := by
  induction k generalizing z with
  | zero => simp [paths,weighted]
  | succ k ih =>
    rw [paths_succ,weighted]
    by_cases h : legal z
    · rw [ite_eq_left h,ite_eq_left h,Finset.sum_union (branch_disjoint k z)]
      rw [Finset.sum_image (by intro a _ b _ e; simpa using e),
        Finset.sum_image (by intro a _ b _ e; simpa using e)]
      simp [pow_succ, ← mul_sum, ih, mul_comm]
    · rw [ite_eq_right h,ite_eq_right h,Finset.union_empty,
        Finset.sum_image (by intro a _ b _ e; simpa using e)]
      simp [ih]

end Collatz.InverseTree
