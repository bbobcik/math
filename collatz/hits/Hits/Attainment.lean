module

public import Hits.Lifts
import Mathlib.Tactic.Linarith

/-! # Exact attainment in Theorem 1.1 -/

@[expose] public section
namespace Collatz.Hits
open Triples

theorem residue {x K : ℕ} (h : Matches x 805 K) : x ≡ 1 [MOD 2^K] := by
  apply Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 2 805 by decide).pow_left K)
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact h

/-- All inputs strictly before the last gap of one are hits.
The last such input and the entire run of twos are misses. -/
theorem switch_count {x : ℕ → ℕ} {a N K : ℕ} (p : Diagram x (budget (a+1)) N)
    (wide : 3 ≤ K) (size : a+1 ≤ N) (last : x N ≡ 1 [MOD 2^K]) :
    count x K N = a := by
  have one (i : ℕ) (hi : i ≤ a) : 3*x i+1 = 2*x (i+1) := by
    have e := p.gap i (by omega)
    rw [show budget (a+1) (i+1)-budget (a+1) i = 1 by unfold budget; omega] at e
    exact e
  have tail (i : ℕ) (lo : a+1 ≤ i) (hi : i ≤ N) : x i ≡ 1 [MOD 2^K] := by
    induction hi using Nat.decreasingInduction with
    | self => exact last
    | of_succ j hj ih =>
      have e := p.gap j hj
      rw [show budget (a+1) (j+1)-budget (a+1) j = 2 by unfold budget; omega] at e
      apply Nat.ModEq.cancel_left_of_coprime
        ((show Nat.Coprime 2 3 by decide).pow_left K)
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      rw [e]
      exact (ih (by omega)).mul_left 4
  have row (i : ℕ) (hi : i < N) : indicator (x i) K = if i < a then 1 else 0 := by
    split
    · exact forced wide (one i (by omega)) (one (i+1) (by omega)) (p.odd _ (by omega))
    · by_cases eq : i = a
      · subst i
        apply clear (q := 3) (Or.inr rfl)
        apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
        rw [one a le_rfl]
        exact (tail (a+1) le_rfl size).mul_left 2
      · exact clear (q := 1) (Or.inl rfl) (by rw [one_mul]; exact tail i (by omega) hi.le)
  have initial (n : ℕ) (hn : n ≤ N) : count x K n = min n a := by
    induction n with
    | zero => simp [count]
    | succ i ih =>
      rw [count, ih (by omega), row i hn]
      split <;> omega
  rw [initial N le_rfl, min_eq_right (by omega)]

/-- The witness may depend on length, width and the requested lower
bound M. This direction needs only three observed bits. -/
theorem attainment (N K M : ℕ) (pos : 0 < N) (wide : 3 ≤ K) :
    ∃ x, Excursion x N ∧ M < x 0 ∧ x 0 % 12 = 3 ∧ count x K N = target N := by
  have size : target N < N := by
    have p : 0 ≤ (2-slope)*N :=
      mul_nonneg (by linarith [slope_bounds.2]) (by positivity)
    apply (Nat.floor_lt p).mpr
    exact mul_lt_of_lt_one_left (by positivity) (by linarith [slope_bounds.1])
  let a := target N + 1
  have bound : (2-slope)*N ≤ (a : ℝ) := by
    unfold a target
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  obtain ⟨x,exc,p,large,mult,last⟩ := largeLift (budget a) N K M
    (by simp [budget]) (fun i _ => by unfold budget; omega)
    (fun _ _ h => prefixSlope bound h) (by omega) 805 (by decide)
  exact ⟨x,exc,large,p.start_class (by simp [budget]) (by simp [budget,a]) pos mult,
    switch_count p wide size (residue last)⟩

end Collatz.Hits
