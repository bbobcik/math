import Hits

/-! # The two main statements in the notation of the paper

Count a set of indices directly. A run of four ones gives two
choices of bit position but only one member of this set. -/

namespace PaperVI
open Collatz.Hits
open scoped Classical
noncomputable section

def F (x : ℕ → ℕ) (K N : ℕ) :=
  ((Finset.range N).filter fun i => ∃ j, j+3 ≤ K ∧
    (x i).testBit j = true ∧ (x i).testBit (j+1) = true ∧ (x i).testBit (j+2) = true).card

theorem count_inputs (x : ℕ → ℕ) (K N : ℕ) : F x K N = count x K N := by
  induction N with
  | zero => simp [F,count]
  | succ n ih =>
    unfold F at *
    rw [Finset.range_add_one,Finset.filter_insert,count,← ih]
    split
    next found =>
      obtain ⟨j,l,a,b,c⟩ := found
      have m : indicator (x n) K ≠ 0 := fun h =>
        (miss_iff _ _).mp h j l (by simp [Collatz.Triples.hit,a,b,c])
      rw [Finset.card_insert_of_notMem (by simp)]
      unfold indicator at *
      split_ifs at * <;> omega
    next none =>
      have m : indicator (x n) K = 0 := by
        apply (miss_iff _ _).mpr
        intro j l e
        simp only [Collatz.Triples.hit,Bool.and_eq_true] at e
        exact none ⟨j,l,e.1.1,e.1.2,e.2⟩
      rw [m,Nat.add_zero]

def admissible (x : ℕ → ℕ) (N : ℕ) :=
  x 0%2 = 1 ∧ (∀ i ≤ N, 1 < x i) ∧
  (∀ i < N, x (i+1)%2 = 1 ∧ ∃ g : ℕ, 0 < g ∧ 3*x i+1 = 2^g*x (i+1)) ∧ x 0 ≤ x N

theorem admissible_iff (x : ℕ → ℕ) (N : ℕ) : admissible x N ↔ Collatz.Hits.Path x N :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun p => ⟨p.odd,p.live,p.step,p.endpoint⟩⟩

def d := Real.log 3 / Real.log 2

theorem minimum (N K : ℕ) (len : 19 ≤ N) (wide : 49 ≤ K) :
    IsLeast {f | ∃ x, admissible x N ∧ F x K N = f} ⌊(2-d)*N⌋₊ ∧
    ∀ M : ℕ, ∃ x, admissible x N ∧ M < x 0 ∧ x 0%12 = 3 ∧ F x K N = ⌊(2-d)*N⌋₊ ∧
      (∀ i, 0 < i → i ≤ N → x 0 < x i) ∧ ∀ i j, i < j → j < N → x i ≠ x j := by
  obtain ⟨least,attain⟩ := Collatz.Hits.minimum N K len wide
  simp only [admissible_iff,count_inputs]
  refine ⟨least,fun M => ?_⟩
  obtain ⟨x,p,g,r,c⟩ := attain M
  exact ⟨x,of_excursion p,g,r,c,p.above,p.distinct⟩

/-- The two obstructions use the same time-index count as the minimum.
The second witness works simultaneously at all smaller widths. -/
theorem length_cutoff :
    ∃ x, admissible x 18 ∧ F x 49 18 < ⌊(2-d)*18⌋₊ := by
  obtain ⟨x,p,h⟩ := Collatz.Hits.length_cutoff
  exact ⟨x,(admissible_iff _ _).mpr p,by rw [count_inputs]; exact h⟩

theorem width_cutoff :
    ∃ x, admissible x 925 ∧ ∀ K ≤ 48, F x K 925 < ⌊(2-d)*925⌋₊ := by
  obtain ⟨x,p,h⟩ := Collatz.Hits.width_cutoff
  refine ⟨x,(admissible_iff _ _).mpr p,fun K hk => ?_⟩
  rw [count_inputs]
  exact h K hk

def δ := 2-d
def ρ (N : ℕ) := d*N - ⌊d*N⌋₊

def D (N : ℕ) : ℕ :=
  if ρ N < δ then 1 else if ρ N < 4*δ-1 then 4
  else if ρ N < 7*δ-2 then 7 else 10

theorem deadline_eq (N : ℕ) : D N = Collatz.Hits.deadline N := rfl

/-- None of the four open intervals loses a boundary case. -/
theorem deadline_table (N : ℕ) (pos : 0 < N) :
    (D N = 1 ∧ 0 < ρ N ∧ ρ N < δ) ∨
    (D N = 4 ∧ δ < ρ N ∧ ρ N < 4*δ-1) ∨
    (D N = 7 ∧ 4*δ-1 < ρ N ∧ ρ N < 7*δ-2) ∨
    (D N = 10 ∧ 7*δ-2 < ρ N ∧ ρ N < 1) :=
  Collatz.Hits.deadline_table N pos

theorem descent (N K : ℕ) (len : 500 ≤ N) (wide : 49 ≤ K) (x : ℕ → ℕ)
    (p : admissible x N) (eq : F x K N = ⌊(2-d)*N⌋₊) :
    ∃ y s : ℕ → ℕ, (∀ i ≤ N, y i = x i) ∧ s 0 = 0 ∧ s N = ⌊d*N⌋₊ ∧
      (∀ i < N+D N, s i < s (i+1) ∧ y (i+1)%2 = 1 ∧
        3*y i+1 = 2^(s (i+1)-s i)*y (i+1)) ∧
      (∀ i ≤ N+D N, 1 < y i) ∧ y (N+D N) < x 0 := by
  rw [count_inputs] at eq
  exact (Collatz.Hits.descent N K len wide).1 x ((admissible_iff x N).mp p) eq

theorem sharp (N K : ℕ) (len : 500 ≤ N) (wide : 49 ≤ K) (M : ℕ) :
    ∃ x, admissible x N ∧ M < x 0 ∧ x 0%12 = 3 ∧ F x K N = ⌊(2-d)*N⌋₊ ∧
      (∀ i < N+D N, Collatz.Triples.Step (x i) (x (i+1))) ∧
      (∀ i ≤ N+D N, 1 < x i) ∧
      (∀ i j, i < j → j ≤ N+D N → x i ≠ x j) ∧
      (∀ i, 0 < i → i < N+D N → x 0 < x i) ∧ x (N+D N) < x 0 := by
  rw [deadline_eq]
  obtain ⟨x,_,p,_,_,_,g,r,c⟩ := (Collatz.Hits.descent N K len wide).2 M
  have pos : 0 < deadline N := by unfold deadline; split_ifs <;> decide
  refine ⟨x,⟨p.odd,fun i h => p.live i (by omega),fun i h => p.step i (by omega),
    (p.above N (by omega) (by omega)).le⟩,g,r,?_,p.step,p.live,p.distinct,p.above,p.below⟩
  rw [count_inputs]
  exact c

#print axioms minimum
#print axioms length_cutoff
#print axioms width_cutoff
#print axioms deadline_eq
#print axioms deadline_table
#print axioms descent
#print axioms sharp
end
end PaperVI
