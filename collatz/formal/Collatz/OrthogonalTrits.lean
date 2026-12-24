module

public import Collatz.LevelDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Orthogonality on the ternary filtration. A fresh trit increment
has zero integral against every function of the older digits. This
property is preserved by multiplying by a cutoff on the parent. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory TritPrice

/-- A function of at most the first n trits. -/
def OnLevel (n : ℕ) (g : TernaryUnit → ℝ) : Prop :=
  ∃ f : ℕ → ℝ, ∀ x : TernaryUnit, g x = f (x.val n)

namespace OnLevel
variable {n m : ℕ} {u v : TernaryUnit → ℝ}

/-- The empty sum is a function at every level. -/
theorem zero (n : ℕ) : OnLevel n (fun _ => 0) := ⟨fun _ => 0,fun _ => rfl⟩

/-- A finer partition still determines every coarser observable. -/
theorem mono (h : OnLevel n u) (le : n ≤ m) : OnLevel m u := by
  obtain ⟨f,h⟩ := h
  exact ⟨fun z => f (z%3^n),fun x => by simp only [h,x.project le]⟩

/-- Sums need no further precision. -/
theorem add (hu : OnLevel n u) (hv : OnLevel n v) : OnLevel n (fun x => u x + v x) := by
  obtain ⟨f,h⟩ := hu
  obtain ⟨g,e⟩ := hv
  exact ⟨fun z => f z+g z,fun x => by simp only [h,e]⟩

/-- Multiplication includes the case of multiplying by a mask. -/
theorem mul (hu : OnLevel n u) (hv : OnLevel n v) : OnLevel n (fun x => u x * v x) := by
  obtain ⟨f,h⟩ := hu
  obtain ⟨g,e⟩ := hv
  exact ⟨fun z => f z*g z,fun x => by simp only [h,e]⟩

/-- Finite sums are still level functions. -/
theorem sum {ι : Type} (s : Finset ι) (g : ι → TernaryUnit → ℝ)
    (h : ∀ i ∈ s, OnLevel n (g i)) : OnLevel n (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The levels used here have finite range. -/
theorem integrable (h : OnLevel n u) : Integrable u uniformUnits := by
  obtain ⟨g,e⟩ := h
  rw [funext e]
  exact integrable_level _ _ _

/-- Every square has finite expectation at a fixed level. -/
theorem square (h : OnLevel n u) : Integrable (fun x => (u x)^2) uniformUnits := by
  simp only [sq]
  exact (h.mul h).integrable

end OnLevel

/-- A martingale difference at a single ternary digit, formulated
by its finite-level measurability and its vanishing pairings. -/
structure TritDiff (n : ℕ) (u : TernaryUnit → ℝ) : Prop where
  level : OnLevel (n+1) u
  orthogonal (v : TernaryUnit → ℝ) (hv : OnLevel n v) : (∫ x, u x * v x ∂uniformUnits) = 0

namespace TritDiff
variable {n : ℕ} {u v : TernaryUnit → ℝ}

/-- The parent may decide which increments to keep. -/
theorem mask (h : TritDiff n u) (hv : OnLevel n v) :
    TritDiff n (fun x => u x * v x) where
  level := h.level.mul (hv.mono (by omega))
  orthogonal g h' := by
    simp_rw [mul_assoc]
    exact h.orthogonal _ (hv.mul h')

/-- All cross terms between distinct levels vanish. -/
theorem squares (g : ℕ → TernaryUnit → ℝ) (s : Finset ℕ)
    (h : ∀ i ∈ s, TritDiff i (g i)) :
    (∫ x, (∑ i ∈ s, g i x)^2 ∂uniformUnits) =
      ∑ i ∈ s, ∫ x, (g i x)^2 ∂uniformUnits := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · simp [e]
    let m := s.max' ne
    have mem : m ∈ s := max'_mem s ne
    let t := s.erase m
    have sub : t ⊂ s := erase_ssubset mem
    have small : OnLevel m (fun x => ∑ i ∈ t, g i x) := by
      apply OnLevel.sum
      intro i hi
      have hy := (mem_erase.mp hi)
      exact (h i hy.2).level.mono (Nat.lt_of_le_of_ne (le_max' _ _ hy.2) hy.1)
    have big := (h _ mem).level
    have prod := (big.mul (small.mono (Nat.le_succ m))).integrable
    have ht := ih t sub fun i hi => h i (sub.1 hi)
    have eq (x) : (∑ i ∈ s, g i x)^2 =
        (∑ i ∈ t, g i x)^2 + (g m x)^2 + 2*(g m x * ∑ i ∈ t, g i x) := by
      rw [← add_sum_erase _ _ mem]
      unfold t
      ring
    simp_rw [eq]
    erw [integral_add (small.square.add big.square) (prod.const_mul _),
      integral_add small.square big.square,integral_const_mul,
      (h m mem).orthogonal _ small,mul_zero,add_zero,ht]
    exact sum_erase_add _ _ mem

end TritDiff

end Collatz.InverseTree
