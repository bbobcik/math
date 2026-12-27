module

public import Hits.Powers

/-! # A Boolean test for all recoveries through cut 163

The extracted gap is only a guess. Each step is accepted by checking
the odd quotient and the full equation. A low intermediate value never
terminates the test unless it equals one.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

def guess (a : ℕ) := (a - (a &&& (a-1))).log2

def recover (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, x, f =>
    if x == 1 then true else
    let a := 3*x+1
    let g := guess a
    let y := a >>> g
    let n := 163-k
    let c := f + indicator x 49
    (0 < g && a == 2^g*y && y%2 == 1 && (n < 19 || y < b || 2*n ≤ (3^n:ℕ).log2+c+1)) &&
      recover b k y c

def recoveries : ℕ → Bool
  | 0 => true
  | i+1 => recover (2*i+3) 163 (2*i+3) 0 && recoveries i

variable {x : ℕ → ℕ} {n : ℕ}

private theorem sound (p : Path x n) (lo : 19 ≤ n) (hi : n ≤ 163)
    (k i : ℕ) (e : i+k = 163) (lt : i < n)
    (h : recover (x 0) k (x i) (count x 49 i) = true) : target n ≤ count x 49 n := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have live := p.live i lt.le
    simp only [recover,beq_iff_eq,show x i ≠ 1 by omega,ite_false,Bool.and_eq_true,
      Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨pos,eq⟩,odd⟩,test⟩,rest⟩ := h
    have same := Step.unique (p.step i lt) ⟨odd,_,pos,eq⟩
    rw [← same,← count.eq_2 x 49 i,show 163-k = i+1 by omega] at test
    rw [← same,← count.eq_2 x 49 i] at rest
    rcases Nat.eq_or_lt_of_le lt with last|next
    · rw [last] at test
      change i+1 = n at last
      rw [last] at test
      have := split_clock (by omega : 0 < n)
      rw [clock_eq] at this
      have endpoint := p.endpoint
      omega
    exact ih (i+1) (by omega) next rest

theorem recovery_bound {m : ℕ} (check : recoveries m = true)
    (p : Path x n) (lo : 19 ≤ n) (hi : n ≤ 163) (small : x 0 ≤ 2*m+1) :
    target n ≤ count x 49 n := by
  apply sound p lo hi 163 0 rfl (by omega)
  rw [count]
  have := p.live 0 (by omega)
  have := p.odd
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [recoveries,Bool.and_eq_true] at check
    by_cases b : x 0 ≤ 2*m+1
    · exact ih check.2 b
    rw [show x 0 = 2*m+3 by omega]
    exact check.1

end Collatz.Hits
