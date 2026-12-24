module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dyadic blocks on an interval of power-of-two length. -/

@[expose] public section
namespace Collatz.InverseTree
open Finset

/-- Consecutive blocks partition the range without overlap. -/
private theorem block_sum (g : ℕ → ℝ) (n m : ℕ) :
    (∑ b ∈ range n, ∑ s ∈ Ico (b*m) ((b+1)*m), g s) =
      ∑ s ∈ range (n*m), g s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.add_mul, one_mul]
    exact sum_range_add_sum_Ico g (Nat.le_add_right (n*m) m)

/-- At each scale the dyadic blocks partition the complete 2^j range. -/
theorem dyadic_sum (g : ℕ → ℝ) {j d : ℕ} (h : d ≤ j) :
    (∑ b ∈ range (2^(j-d)), ∑ s ∈ Ico (b*2^d) ((b+1)*2^d), g s) =
      ∑ s ∈ range (2^j), g s := by
  rw [block_sum,← pow_add, Nat.sub_add_cancel h]

/-- The greatest multiple of 2^d not exceeding the prefix length. -/
private def boundary (k d : ℕ) : ℕ := k/2^d*2^d

/-- Consecutive boundaries either agree or differ by one aligned block. -/
private theorem boundary_step (k d : ℕ) :
    ∃ b : ℕ, boundary k (d+1) = b*2^d ∧
      (boundary k d = b*2^d ∨ boundary k d = (b+1)*2^d) := by
  let r := k/2^d
  let b := 2*(r/2)
  have q : r = 2*(r/2) ∨ r = 2*(r/2)+1 := by omega
  refine ⟨b,?_,?_⟩
  · unfold boundary b r
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    ring
  · unfold boundary b r
    dsimp [r] at q
    rcases q with h|h
    · left
      exact congrArg (fun t => t*2^d) h
    · right
      exact congrArg (fun t => t*2^d) h

/-- Prefix sums at successive rounded boundaries telescope. -/
private theorem boundary_telescope (f : ℕ → ℝ) (k j : ℕ) (h : k ≤ 2^j) :
    (∑ d ∈ range (j+1),
      ((∑ s ∈ range (boundary k d), f s) -
       (∑ s ∈ range (boundary k (d+1)), f s))) = ∑ s ∈ range k, f s := by
  rw [sum_range_sub']
  have top : boundary k (j+1) = 0 := by
    unfold boundary
    have bound : k < 2^(j+1) := by
      have pos : 0 < 2^j := by positivity
      rw [pow_succ]
      nlinarith
    rw [Nat.div_eq_of_lt bound]
    simp
  rw [top]
  simp [boundary]

/-- The telescoping increment is zero or one block at its scale, so its
square is bounded by the sum of all squared blocks at that scale. -/
private theorem boundary_square (f : ℕ → ℝ) {j k d : ℕ}
    (hk : k ≤ 2^j) (hd : d ≤ j)
    (C : ℕ → ℕ → ℝ) (pos : ∀ d b, 0 ≤ C d b)
    (bound : ∀ d b : ℕ, (b+1)*2^d ≤ k →
      (∑ s ∈ Ico (b*2^d) ((b+1)*2^d), f s)^2 ≤ C d b) :
    ((∑ s ∈ range (boundary k d), f s) -
      (∑ s ∈ range (boundary k (d+1)), f s))^2 ≤
      ∑ b ∈ range (2^(j-d)), C d b := by
  obtain ⟨b,eb,eq|eq⟩ := boundary_step k d
  · rw [eb,eq,sub_self,zero_pow (by decide)]
    exact sum_nonneg fun _ _ => pos d _
  · have hbnd : (b+1)*2^d ≤ k := by
      rw [← eq]
      exact Nat.div_mul_le_self k (2^d)
    have hp : 2^(j-d)*2^d = 2^j := by rw [← pow_add,Nat.sub_add_cancel hd]
    have hb : b < 2^(j-d) := by
      have hm : (b+1)*2^d ≤ 2^(j-d)*2^d := by rw [hp]; omega
      have := Nat.le_of_mul_le_mul_right hm (by positivity)
      omega
    have e : (∑ s ∈ range ((b+1)*2^d), f s) -
        (∑ s ∈ range (b*2^d), f s) =
        ∑ s ∈ Ico (b*2^d) ((b+1)*2^d), f s := by
      have hs := sum_range_add_sum_Ico f (show b*2^d ≤ (b+1)*2^d by nlinarith)
      linarith
    rw [eb,eq,e]
    exact (bound d b hbnd).trans (single_le_sum (f := C d)
      (fun r _ => pos d r) (mem_range.mpr hb))

/-- Every prefix uses at most one dyadic block per scale. Cauchy's inequality
then bounds its squared sum by the number of scales times their energies. -/
theorem dyadic_prefix_of_block (f : ℕ → ℝ) {j k : ℕ} (h : k ≤ 2^j)
    (C : ℕ → ℕ → ℝ) (pos : ∀ d b, 0 ≤ C d b)
    (bound : ∀ d b : ℕ, (b+1)*2^d ≤ k →
      (∑ s ∈ Ico (b*2^d) ((b+1)*2^d), f s)^2 ≤ C d b) :
    (∑ s ∈ range k, f s)^2 ≤ ((j:ℝ)+1) *
      ∑ d ∈ range (j+1), ∑ b ∈ range (2^(j-d)), C d b := by
  let F (d : ℕ) := (∑ s ∈ range (boundary k d), f s) -
    (∑ s ∈ range (boundary k (d+1)), f s)
  have cs := sum_mul_sq_le_sq_mul_sq (range (j+1)) (fun _ => (1:ℝ)) F
  have cs' : (∑ s ∈ range k, f s)^2 ≤ ((j:ℝ)+1) * ∑ d ∈ range (j+1), F d^2 := by
    simpa [F,boundary_telescope f k j h] using cs
  apply cs'.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro d hd
  exact boundary_square f h (by have := mem_range.mp hd; omega) C pos bound

/-- For ordinary prefix sums each block pays its own square. -/
theorem dyadic_prefix (f : ℕ → ℝ) {j k : ℕ} (h : k ≤ 2^j) :
    (∑ s ∈ Finset.range k, f s)^2 ≤ ((j:ℝ)+1) *
      ∑ d ∈ Finset.range (j+1), ∑ b ∈ Finset.range (2^(j-d)),
        (∑ s ∈ Finset.Ico (b*2^d) ((b+1)*2^d), f s)^2 :=
  dyadic_prefix_of_block f h
    (fun d b => (∑ s ∈ Ico (b*2^d) ((b+1)*2^d), f s)^2)
    (fun _ _ => sq_nonneg _) (fun _ _ _ => le_rfl)

end Collatz.InverseTree
