module

public import Hits.High
public import Hits.Paths
import Mathlib.Tactic.Linarith

/-! # From the endpoint comparison to nonnegative score -/

@[expose] public section
namespace Collatz.Hits
open Real Triples
variable {x s : ℕ → ℕ} {N : ℕ}

theorem nonnegative (cert : joint [] 89 = true) (cov : Covered 0 9000)
    (d : Diagram x s (N+10)) (zero : s 0 = 0)
    (p : Path x N) (few : count x 49 N ≤ target N) (len : 0 < N) : 0 ≤ score x s N := by
  have two := logTwo
  obtain ⟨i,l,high,last⟩ := first_small x N 18000
  have total := high_err cert d (by omega : 0 ≤ i) l (fun j _ r => high j r)
  have tail : 2*(err x s N-err x s i) ≤ log 2 := by
    rcases last with rfl|low
    · linarith
    have part : Diagram x s N :=
      ⟨fun i a => d.odd i (by omega),fun i j a b => d.mono i j a (by omega),
        fun i a => d.rise i (by omega),fun i a => d.step i (by omega)⟩
    exact small_err cov p part l low
  have loss : (score x s N:ℝ)-score x s i ≤ 4 :=
    by exact_mod_cast four d l (by omega : N ≤ N+10)
  have w := mul_le_mul_of_nonneg_right loss (by linarith : 0 ≤ log 2)
  rw [show score x s 0 = 0 by simp [score,count,zero],Int.cast_zero] at total
  have top : 24*(err x s N-err x s 0) ≤ (21-(score x s N:ℝ))*log 2 := by linarith
  have base : 0 < (x 0:ℝ) := by exact_mod_cast (show 0 < x 0 by have := p.live 0 (by omega); omega)
  have endpoint := log_le_log base (show (x 0:ℝ) ≤ x N by exact_mod_cast p.endpoint)
  have excess : (clock N:ℝ)+1 ≤ (s N:ℝ)+score x s N := by
    have := split_clock len
    exact_mod_cast (show (clock N:ℤ)+1 ≤ (s N:ℤ)+score x s N by unfold score; omega)
  have clockBound : (N:ℝ)*log 3 < ((clock N:ℝ)+1)*log 2 := by
    have r := (region len).2
    unfold rho Triples.slope at r
    rw [div_mul_eq_mul_div] at r
    rw [mul_comm (N:ℝ)]
    exact (div_lt_iff₀ (by linarith : 0 < log 2)).mp (by linarith)
  have front := mul_le_mul_of_nonneg_right excess (by linarith : 0 ≤ log 2)
  by_contra! neg
  have negR : (score x s N:ℝ) ≤ -1 := by exact_mod_cast (show score x s N ≤ -1 by omega)
  have low := mul_le_mul_of_nonneg_right negR (by linarith : 0 ≤ log 2)
  unfold err at top
  rw [zero,Nat.cast_zero] at top
  linarith

theorem estimates (cert : joint [] 89 = true) (cov : Covered 0 9000)
    (len : 0 < N) : Estimates N := by
  intro x s d zero path few
  have base : score x s 0 = 0 := by simp [score,count,zero]
  refine ⟨⟨fun i j a b => four d a (by omega),?_,?_,?_⟩,
    nonnegative cert cov d zero path few len⟩
  · intro p t u ph len hi run
    have := cut d ph (Nat.zero_le t) len (by omega) run
    omega
  · intro p t u ph len hi run bad
    exact departure d ph (by omega) (by omega) run bad
  intro i hi free
  have := free_bound cert d (Nat.zero_le i) (by omega) (fun t _ => free t)
  simpa [weight,base,zero] using this

end Collatz.Hits
