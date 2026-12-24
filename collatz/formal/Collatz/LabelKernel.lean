module

public import Collatz.PrefixDensity
public import Collatz.Occupation
public import Collatz.StationaryPressure
import Mathlib.Tactic.Linarith

/-!
# Reading a bounded label before a transition

Read a bounded natural label before each transition. A word acts
on a final reward by retaining precisely those paths that read it.
This linear action allows selection without dividing by a null mass.
-/

@[expose] public section
noncomputable section
namespace FiniteMean
open StationaryWords Finset
variable {X : Type}

/-- The bound on a label gives both finite branching and a mean bound. -/
structure Reader (X : Type) (B : ℕ) extends Kernel X where
  /-- Symbol observed at the current state before advancing. -/
  label : X → ℕ
  /-- A common finite alphabet suffices for all states. -/
  bound (x : X) : label x < B

namespace Reader
variable {B : ℕ} (R : Reader X B) {f g : X → ℝ} {μ : Mean X}

/-- Keep paths matching the requested labels and evaluate f after the final transition. -/
def read : List ℕ → (X → ℝ) → X → ℝ
  | [], f => f
  | i :: w, f => fun x => (if R.label x = i then 1 else 0) * R.act (read w f) x

/-- Reading with terminal value one counts the probability of matching the entire word. -/
def chance (w : List ℕ) := R.read w (fun _ => 1)

/-- Average word probabilities over the initial state to obtain the output process. -/
def law (μ : Mean X) : Law := fun w => μ (R.chance w)

/-- A fixed finite read preserves the finite range needed to take expectations. -/
theorem simple_read (w : List ℕ) (hf : Simple f) : Simple (R.read w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact (indicator (fun x => R.label x = i)).mul (R.simple ih)

/-- Word probabilities are admissible observables of the initial state. -/
theorem simple_chance (w : List ℕ) : Simple (R.chance w) := R.simple_read w (constant 1)

/-- Keeping only matching paths preserves comparisons between terminal rewards. -/
theorem read_mono (w : List ℕ) (hf : Simple f) (hg : Simple g) (le : ∀ x, f x ≤ g x) :
    ∀ x, R.read w f x ≤ R.read w g x := by
  induction w with
  | nil => exact le
  | cons i w ih =>
    intro x
    exact mul_le_mul_of_nonneg_left
      ((R.prob x).mono (R.simple_read w hf) (R.simple_read w hg) ih)
      (by split <;> norm_num : (0 : ℝ) ≤ if R.label x = i then 1 else 0)

/-- A constant reward multiplier can be applied after reading the word. -/
theorem read_scale (w : List ℕ) (c : ℝ) (hf : Simple f) :
    R.read w (fun x => c * f x) = fun x => c * R.read w f x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [read, ih]
    rw [show R.act (fun x => c * R.read w f x) x = c * R.act (R.read w f) x from
      (R.prob x).scale c (R.simple_read w hf), mul_left_comm]

/-- Sum terminal rewards before or after a common read. -/
theorem read_sum {Y : Type} (w : List ℕ) (s : Finset Y) {a : Y → X → ℝ}
    (h : ∀ i, Simple (a i)) :
    R.read w (fun x => ∑ i ∈ s, a i x) = fun x => ∑ i ∈ s, R.read w (a i) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [read, ih]
    rw [show R.act (fun x => ∑ j ∈ s, R.read w (a j) x) x =
      ∑ j ∈ s, R.act (R.read w (a j)) x from
        (R.prob x).sum s (fun j => R.simple_read w (h j)), mul_sum]

/-- At a cut in the word, use the expected suffix reward as the prefix terminal value. -/
theorem read_append (u v : List ℕ) (f : X → ℝ) :
    R.read (u ++ v) f = R.read u (R.read v f) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, read, ih]

/-- Summing all words of length n leaves just n unrestricted transitions. -/
theorem forget (n : ℕ) (hf : Simple f) :
    (fun x => ∑ w ∈ alphabet B n, R.read w f x) = R.act^[n] f := by
  induction n with
  | zero => simp [alphabet, read]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext x
    rw [alphabet_sum B n (fun w => R.read w f x)]
    rw [sum_comm]
    simp only [read, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, R.bound, ↓reduceIte]
    exact ((R.prob x).sum (alphabet B n) (fun w => R.simple_read w hf)).symm

/-- Matching a word has probability between zero and one from every state. -/
theorem chance_bounds (w : List ℕ) (x : X) : R.chance w x ∈ Set.Icc (0 : ℝ) 1 := by
  induction w generalizing x with
  | nil => exact ⟨zero_le_one, le_rfl⟩
  | cons i w ih =>
    change (if R.label x = i then 1 else 0) * R.act (R.chance w) x ∈ _
    split
    · rw [one_mul]; exact (R.prob x).bound (R.simple_chance w) ih
    simp

/-- A single label outside the reader alphabet rules out the entire word. -/
theorem absent (w : List ℕ) (i : ℕ) (hi : i ∈ w) (big : B ≤ i) :
    R.chance w = fun _ => 0 := by
  induction w with
  | nil => simp at hi
  | cons j w ih =>
    funext x
    change (if R.label x = j then 1 else 0) * R.act (R.chance w) x = 0
    rcases List.mem_cons.mp hi with rfl | a
    · simp [ne_of_lt ((R.bound x).trans_le big)]
    rw [ih a, show R.act (fun _ => 0) x = 0 from (R.prob x).const 0, mul_zero]

/-- Summing over the next label removes that constraint while retaining its transition. -/
theorem next (w : List ℕ) (hf : Simple f) :
    (fun x => ∑ i ∈ range B, R.read (w ++ [i]) f x) = R.read w (R.act f) := by
  have one : (fun x => ∑ i ∈ range B, R.read [i] f x) = R.act f := by
    funext x
    simp [read, ite_mul, R.bound]
  simp_rw [read_append]
  rw [← R.read_sum w (range B) (a := fun i => R.read [i] f) (fun i => R.simple_read _ hf), one]

/-- Stationary input gives a stationary finite-alphabet output. -/
theorem restricted (h : R.Fixed μ) : Restricted B (R.law μ) := by
  have cut (w : List ℕ) (i : ℕ) (hi : i ∈ w) (big : B ≤ i) : R.law μ w = 0 := by
    rw [law, R.absent w i hi big, h.1.const]
  refine ⟨⟨h.1.const 1, fun w => h.1.bound (R.simple_chance w) (R.chance_bounds w), ?_⟩, cut⟩
  intro w
  constructor
  · have eq : ∑ i ∈ range B, R.law μ (i :: w) = R.law μ w := by
      unfold law
      rw [← h.1.sum (range B) (a := fun i => R.chance (i :: w)) (fun _ => R.simple_chance _)]
      refine Eq.trans ?_ (h.2 _ (R.simple_chance w))
      congr 1
      funext x
      simp [chance, read, ite_mul, R.bound]
    rw [← eq]
    exact hasSum_sum_of_ne_finset_zero fun i hi => cut _ i (by simp) (by simpa using hi)
  have eq : ∑ i ∈ range B, R.law μ (w ++ [i]) = R.law μ w := by
    unfold law chance
    rw [← h.1.sum (range B) (a := fun i => R.read (w ++ [i]) (fun _ => 1))
      (fun _ => R.simple_chance _), R.next w (constant 1),
      show R.act (fun _ => 1) = fun _ => 1 from funext fun x => (R.prob x).const 1]
  rw [← eq]
  exact hasSum_sum_of_ne_finset_zero fun i hi => cut _ i (by simp) (by simpa using hi)

end Reader
end FiniteMean
