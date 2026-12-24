module

public import Collatz.PrefixMaximum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Orthogonality with a growing denominator. Each increment can be
charged at the current, parent-visible weight even when the final
weight used on the whole sum sees all future trits. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

namespace OnLevel
variable {n : ℕ} {u v : TernaryUnit → ℝ}

/-- Composing finite observations with any real function preserves
the finite level. No measurability on the whole real line is needed. -/
theorem map (h : OnLevel n u) (f : ℝ → ℝ) : OnLevel n (fun x => f (u x)) := by
  obtain ⟨g,e⟩ := h
  exact ⟨fun z => f (g z),fun x => by simp only [e]⟩

/-- Two observations made on the same partition can be combined. -/
theorem map₂ (h : OnLevel n u) (k : OnLevel n v) (f : ℝ → ℝ → ℝ) :
    OnLevel n (fun x => f (u x) (v x)) := by
  obtain ⟨g,e⟩ := h
  obtain ⟨l,a⟩ := k
  exact ⟨fun z => f (g z) (l z),fun x => by simp only [e,a]⟩

/-- Division here uses the ordinary Lean convention on zero. -/
theorem div (h : OnLevel n u) (k : OnLevel n v) :
    OnLevel n (fun x => u x / v x) := h.map₂ k (· / ·)

end OnLevel

/-- A strictly positive denominator known before each new increment
and increasing as the partition is refined. -/
structure ParentWeight (V : ℕ → TernaryUnit → ℝ) : Prop where
  level : ∀ i, OnLevel i (V i)
  pos : ∀ i x, 0 < V i x
  mono : ∀ {i j}, i ≤ j → ∀ x, V i x ≤ V j x

/-- A finite family of differences has a common finite level. -/
theorem joint_level {g : ℕ → TernaryUnit → ℝ} (h : ∀ i, TritDiff i (g i)) (S : Finset ℕ) :
    OnLevel (S.sup id+1) (fun x => ∑ i ∈ S, g i x) := by
  apply OnLevel.sum
  intro i hi
  exact (h i).level.mono (Nat.add_le_add_right (le_sup (f := id) hi) 1)

/-- The weighted square of the sum is integrable, for any finite
terminal observation in the denominator. -/
theorem square_div_int {u d : TernaryUnit → ℝ} {a b : ℕ}
    (hu : OnLevel a u) (hd : OnLevel b d) :
    Integrable (fun x => (u x)^2 / d x) uniformUnits :=
  (((hu.mono (le_max_left a b)).map (· ^ 2)).div (hd.mono (le_max_right a b))).integrable

/-- Increase the denominator after each step. Expansion at the last
trit has a cross term whose other factor is visible to the parent. -/
theorem ParentWeight.squares {V g : ℕ → TernaryUnit → ℝ} (w : ParentWeight V)
    (h : ∀ i, TritDiff i (g i)) (S : Finset ℕ) {N : ℕ}
    (hi : ∀ i ∈ S, i ≤ N) :
    (∫ x, (∑ i ∈ S, g i x)^2 / V N x ∂uniformUnits) ≤
      ∑ i ∈ S, ∫ x, (g i x)^2 / V i x ∂uniformUnits := by
  induction S using Finset.strongInductionOn generalizing N with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · simp [e]
    let m := s.max' ne
    have mem : m ∈ s := max'_mem s ne
    let t := s.erase m
    have sub : t ⊂ s := erase_ssubset mem
    have le (i) (p : i ∈ t) : i < m :=
      lt_of_le_of_ne (le_max' _ _ (mem_erase.mp p).2) (mem_erase.mp p).1
    let A (x) := ∑ i ∈ t, g i x
    have low : OnLevel m A := OnLevel.sum t g (fun i a => (h i).level.mono (le i a))
    have top := (h m).level
    have cross := low.div (w.level m)
    have prod := (top.mul (cross.mono (Nat.le_succ m))).integrable
    have step := ih t sub (N := m) (fun i p => (le i p).le)
    have eq (x) : (∑ i ∈ s, g i x)^2 / V m x =
        (A x)^2 / V m x + (g m x)^2 / V m x + 2*(g m x * (A x / V m x)) := by
      rw [← add_sum_erase _ _ mem]
      unfold A t
      ring
    apply le_trans (b := ∫ x, (∑ i ∈ s, g i x)^2 / V m x ∂uniformUnits)
    · apply integral_mono (square_div_int (joint_level h s) (w.level N))
        (square_div_int (joint_level h s) (w.level m))
      intro x
      exact div_le_div_of_nonneg_left (sq_nonneg _) (w.pos m x) (w.mono (hi _ mem) x)
    simp_rw [eq]
    have a := square_div_int low (w.level m)
    have b := square_div_int top (w.level m)
    erw [integral_add (a.add b) (prod.const_mul _),integral_add a b,integral_const_mul,
      (h m).orthogonal _ cross,mul_zero,add_zero]
    exact (add_le_add_left step _).trans_eq (sum_erase_add _ _ mem)

/-- Stop the denominator changing after the prescribed terminal level. -/
theorem ParentWeight.stop {V : ℕ → TernaryUnit → ℝ} (w : ParentWeight V) (N : ℕ) :
    ParentWeight (fun i => V (min i N)) where
  level _ := (w.level _).mono (min_le_left _ _)
  pos _ := w.pos _
  mono h := w.mono (min_le_min h le_rfl)

/-- At every trit prefix the absolute sum is bounded by the common
denominator times the dyadic cost, on the square scale. -/
def weightedBound (j : ℕ) (g V : ℕ → TernaryUnit → ℝ) :=
  prefixBound j (fun i x => g i x / √(V (2^j) x))

/-- The pointwise estimate holds for any choice of stopping prefix. -/
theorem ParentWeight.prefix_le_sq {V : ℕ → TernaryUnit → ℝ} (w : ParentWeight V)
    (g : ℕ → TernaryUnit → ℝ) (x : TernaryUnit) {u j : ℕ} (h : u ≤ 2^j) :
    (∑ i ∈ range u, g i x)^2 / V (2^j) x ≤ weightedBound j g V x := by
  have b := prefix_le (fun i x => g i x / √(V (2^j) x)) x h
  rw [← sum_div,div_pow,sq_sqrt (w.pos _ _).le] at b
  exact b

/-- Expected cost of all prefixes. The final denominator is used
for the maximal bound, the smaller parent weights pay for each step. -/
theorem ParentWeight.prefix_cost {V g : ℕ → TernaryUnit → ℝ} (w : ParentWeight V)
    (h : ∀ i, TritDiff i (g i)) (j : ℕ) :
    Integrable (weightedBound j g V) uniformUnits ∧
    (∫ x, weightedBound j g V x ∂uniformUnits) ≤ ((j:ℝ)+1)^2 *
      ∑ i ∈ range (2^j), ∫ x, (g i x)^2 / V i x ∂uniformUnits := by
  let N := 2^j
  let u (i : ℕ) (x) := g i x / √(V N x)
  let c (i) := ∫ x, (g i x)^2 / V (min i N) x ∂uniformUnits
  have eq (S : Finset ℕ) (x) :
      (∑ i ∈ S, u i x)^2 = (∑ i ∈ S, g i x)^2 / V N x := by
    unfold u
    rw [← sum_div,div_pow,sq_sqrt (w.pos _ _).le]
  have int (S : Finset ℕ) : Integrable (fun x => (∑ i ∈ S, u i x)^2) uniformUnits := by
    simp_rw [eq]
    exact square_div_int (joint_level h S) (w.level _)
  have cost (S : Finset ℕ) : (∫ x, (∑ i ∈ S, u i x)^2 ∂uniformUnits) ≤ ∑ i ∈ S, c i := by
    simp_rw [eq]
    have b := (w.stop N).squares h S (N := S.sup id + N)
      (fun i p => le_trans (le_sup (f := id) p) (Nat.le_add_right _ _))
    simpa only [min_eq_right (Nat.le_add_left N (S.sup id))] using b
  obtain ⟨a,b⟩ := prefix_integral j u c int cost
  refine ⟨a,b.trans_eq ?_⟩
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [c,min_eq_left (show i ≤ N from (mem_range.mp hi).le)]

end Collatz.InverseTree
