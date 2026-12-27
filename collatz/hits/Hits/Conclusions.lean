module

public import Hits.Estimates
public import Hits.Minimum

/-! # The two conclusions from the common finite certificate

The auxiliary diagram can continue at one. Restrict its use to the
cut through which the proof has established survival. -/

@[expose] public section
namespace Collatz.Hits
open Triples

theorem least_of_tree (tree : joint [] 89 = true) (N K : ℕ) (len : 19 ≤ N) (wide : 49 ≤ K) :
    IsLeast {f | ∃ x, Path x N ∧ count x K N = f} (target N) :=
  minimum_of_checks tree (estimates tree tail_coverage (by omega)) len K wide

theorem descent_of_tree (tree : joint [] 89 = true) {N K : ℕ} {x : ℕ → ℕ}
    (len : 500 ≤ N) (wide : 49 ≤ K) (p : Path x N) (hits : count x K N = target N) :
    ∃ y s : ℕ → ℕ, (∀ i ≤ N, y i = x i) ∧ s 0 = 0 ∧ s N = clock N ∧
      (∀ i < N+deadline N, s i < s (i+1) ∧ y (i+1)%2 = 1 ∧
        3*y i+1 = 2^(s (i+1)-s i)*y (i+1)) ∧
      (∀ i ≤ N+deadline N, 1 < y i) ∧ y (N+deadline N) < x 0 := by
  obtain ⟨_,y,s,same,d,zero,total,live,below⟩ :=
    long_path (estimates tree tail_coverage (by omega)) p len K wide hits.le
  have cap : deadline N ≤ 10 := by unfold deadline; split_ifs <;> decide
  refine ⟨y,s,same,zero,total,?_,live,below⟩
  intro i hi
  exact ⟨d.rise i (by omega), d.odd (i+1) (by omega), d.gap i (by omega)⟩

/-- The four open intervals, with the upper endpoint of the
last interval stated as one, as in Theorem 1.2. -/
theorem deadline_table (N : ℕ) (len : 0 < N) :
    (deadline N = 1 ∧ 0 < rho N ∧ rho N < delta) ∨
    (deadline N = 4 ∧ delta < rho N ∧ rho N < 4*delta-1) ∨
    (deadline N = 7 ∧ 4*delta-1 < rho N ∧ rho N < 7*delta-2) ∨
    (deadline N = 10 ∧ 7*delta-2 < rho N ∧ rho N < 1) := by
  rcases records len with a|b|c|d
  · exact .inl ⟨a.1,(region len).1,a.2⟩
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl c))
  exact .inr (.inr (.inr ⟨d.1,d.2.1,(region len).2⟩))

end Collatz.Hits
