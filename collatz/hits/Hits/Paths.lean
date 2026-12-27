module

public import Hits.Persistence
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Choose

/-! # The stopped path and the auxiliary continuation

The forward equations can always be continued algebraically, even
at one. A conclusion about a stopped path must prove survival on
that continuation through the requested cut.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

variable {x : ℕ → ℕ} {N : ℕ}

private theorem next (a : ℕ) (odd : a%2 = 1) : ∃ b, Step a b := by
  obtain ⟨k,b,⟨j,h⟩,e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 3*a+1 ≠ 0)
  refine ⟨b,by omega,k,?_,e⟩
  by_contra! h
  have : k = 0 := by omega
  rw [this,pow_zero,one_mul] at e
  omega

theorem extend (p : Path x N) (L : ℕ) :
    ∃ y s, (∀ i ≤ N, y i = x i) ∧ Diagram y s (N+L) ∧ s 0 = 0 := by
  have more (k : ℕ) : ∃ y : ℕ → ℕ, (∀ i ≤ N, y i = x i) ∧
      (∀ i < N+k, Step (y i) (y (i+1))) ∧ y (N+k)%2 = 1 := by
    induction k with
    | zero =>
      refine ⟨x,fun _ _ => rfl,p.step,?_⟩
      cases N with
      | zero => exact p.odd
      | succ n => exact (p.step n (by omega)).1
    | succ k ih =>
      obtain ⟨y,e,steps,odd⟩ := ih
      obtain ⟨a,h⟩ := next _ odd
      let z := fun i => if i ≤ N+k then y i else a
      refine ⟨z,fun i hi => by simpa [z,show i ≤ N+k by omega] using e i hi,?_,?_⟩
      · intro i hi
        by_cases last : i = N+k
        · subst i; simpa [z] using h
        simpa [z,show i ≤ N+k by omega,show i+1 ≤ N+k by omega] using steps i (by omega)
      · simpa [z,show ¬N+k.succ ≤ N+k by omega] using h.1
  obtain ⟨y,e,steps,_⟩ := more L
  have pick : ∀ i < N+L, ∃ g, 0 < g ∧ 3*y i+1 = 2^g*y (i+1) :=
    fun i hi => (steps i hi).2
  choose! g hg eq using pick
  let s := fun i => ∑ j ∈ Finset.range i, g j
  refine ⟨y,s,e,diagram_of_gaps (by rw [e 0 (by omega)]; exact p.odd) ?_,by simp [s]⟩
  intro i hi
  have a : s (i+1) = s i + g i := Finset.sum_range_succ _ _
  rw [a,Nat.add_sub_cancel_left]
  exact ⟨(steps i hi).1,by have := hg i hi; omega,eq i hi⟩

theorem same_count {y : ℕ → ℕ} (same : ∀ i ≤ N, y i = x i) (K : ℕ) :
    count y K N = count x K N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [count,count,same n (by omega),ih (fun i h => same i (by omega))]

/-- At the requested length, endpoint comparison and the hit count
are the only path hypotheses of the two remaining estimates. -/
def Estimates (N : ℕ) := ∀ y s : ℕ → ℕ, Diagram y s (N+10) → s 0 = 0 →
  Path y N → count y 49 N ≤ target N → Local y s N ∧ 0 ≤ score y s N

theorem long_path (est : Estimates N) (p : Path x N) (long : 500 ≤ N)
    (K : ℕ) (wide : 49 ≤ K) (few : count x K N ≤ target N) :
    count x K N = target N ∧
    ∃ y s, (∀ i ≤ N, y i = x i) ∧ Diagram y s (N+10) ∧ s 0 = 0 ∧ s N = clock N ∧
      (∀ i ≤ N+deadline N, 1 < y i) ∧ y (N+deadline N) < x 0 := by
  obtain ⟨y,s,same,d,zero⟩ := extend p 10
  have yp : Path y N := by
    refine ⟨d.odd 0 (by omega),fun i hi => by rw [same i hi]; exact p.live i hi,?_,?_⟩
    · intro i hi
      rw [same i hi.le,same (i+1) hi]
      exact p.step i hi
    rw [same 0 (by omega),same N le_rfl]
    exact p.endpoint
  rw [← same_count same K] at few ⊢
  obtain ⟨localEst,nonneg⟩ := est y s d zero yp ((mono y N wide).trans few)
  obtain ⟨hits,total,live,below⟩ := long_of_local yp long wide few d zero localEst nonneg
  exact ⟨hits,y,s,same,d,zero,total,live,by rwa [same 0 (by omega)] at below⟩

theorem long_minimum (est : Estimates N) (long : 500 ≤ N) (K : ℕ) (wide : 49 ≤ K) :
    IsLeast {f | ∃ x, Path x N ∧ count x K N = f} (target N) := by
  obtain ⟨x,exc,_,_,hits⟩ := attainment N K 0 (by omega) (by omega)
  refine ⟨⟨x,of_excursion exc,hits⟩,?_⟩
  rintro f ⟨y,p,rfl⟩
  by_contra! h
  exact h.ne (long_path est p long K wide h.le).1

end Collatz.Hits
