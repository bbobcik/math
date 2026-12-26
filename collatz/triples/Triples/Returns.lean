module

public import Triples.Deficit
import Mathlib.Tactic.Linarith

/-!
# Closing a signed path inside one block (Section 4)

The cycle inequality is needed only for finite returns. Its precision
P is chosen before observing a path. A larger H keeps at least P bits
throughout the block and makes the final representative unique.
-/

@[expose] public section
namespace Collatz.Triples

/-- Finite form of the supporting line. The variables x are any
positive-word residues agreeing with the signed path. No condition
about growth above the initial input is used in this test. -/
def CycleTest (A L P : ℕ) : Prop :=
  ∀ (n : ℕ) (z : ℕ → ℤ) (x s : ℕ → ℕ), 0 < n → n ≤ L →
    s 0 = 0 → |z 0| ≤ 2^A → z n = z 0 →
    (∀ i < n, SignedStep (z i) (z (i+1)) (s (i+1)-s i)) →
    (∀ i < n, Matches (x i) (z i) P) →
    61*n ≤ 3*cost x P n + 36*s n

/-- Precision sufficient both for the test and for signed uniqueness. -/
def enough (A L P : ℕ) := 2*(A+10*L)+P+2

/-- When the endpoint has the same low representative it is a
genuine return, including the last division. -/
theorem Diagram.return_bound {x s : ℕ → ℕ} {n A L H P K : ℕ} {z : ℤ}
    (p : Diagram x s n) (start : s 0 = 0) (pos : 0 < n) (len : n ≤ L)
    (test : CycleTest A L P) (precise : enough A L P ≤ H) (width : P ≤ K)
    (small : |z| ≤ 2^A) (first : Matches (x 0) z H) (last : Matches (x n) z H) :
    61*n ≤ 3*cost x K n + 36*s n := by
  unfold enough at precise
  have follow := p.track start small first n le_rfl (by omega)
  have spent := follow.spent
  have bound : |shadow s z n| ≤ 2^(A+10*n) :=
    (le_mul_of_one_le_left (abs_nonneg _) (by exact one_le_pow₀ (by decide))).trans
      follow.growth
  -- A repeated label gives a congruence with the initial representative. The growth
  -- estimate makes the modulus larger than the possible difference.
  have close : |z-shadow s z n| < 2^(H-s n) := by
    have low : (2 : ℤ)^A ≤ 2^(A+10*n) := pow_le_pow_right₀ (by decide) (by omega)
    have high : (2 : ℤ)^(A+10*n+2) ≤ 2^(H-s n) :=
      pow_le_pow_right₀ (by decide) (by omega)
    rw [pow_add _ _ 2] at high
    have hp : (0 : ℤ) < 2^(A+10*n) := by positivity
    linarith [abs_sub z (shadow s z n)]
  have eq := signed_unique (Int.ModEq.trans (Int.ModEq.symm follow.matchAt)
    (last.lower (Nat.sub_le _ _))) close
  have all : ∀ i < n, Matches (x i) (shadow s z i) P := by
    intro i hi
    have h := p.track start small first i hi.le (by omega)
    have := h.spent
    exact h.matchAt.lower (by omega)
  have score := test n (shadow s z) x s pos len start small eq follow.exactSteps all
  have := cost_mono x n width
  omega

/-- The arithmetic deficit in the supporting inequality after i steps.
Using integers avoids saturating a surplus at zero. -/
def deficit (x s : ℕ → ℕ) (K i : ℕ) : ℤ :=
  61*i - 3*(cost x K i : ℤ) - 36*(s i : ℤ)

/-- Inside each block a repeated label forces nonincrease. The label
count includes every incomplete block. -/
theorem Diagram.deficit_bound {x s : ℕ → ℕ} {N A L H P K : ℕ}
    (p : Diagram x s N) (start : s 0 = 0) (len : 0 < L)
    (test : CycleTest A L P) (precise : enough A L P ≤ H) (width : H ≤ K) :
    61*N ≤ 3*cost x K N + 36*s N +
      25*((N/L+1)*capacity A + (exceptions x N A H).card) := by
  have rise : ∀ i < N, deficit x s K (i+1) ≤ deficit x s K i+25 := by
    intro i hi
    have := p.rise i hi
    unfold deficit
    rw [cost]
    omega
  -- Distinct exceptional rows receive distinct labels. A repeated label therefore
  -- supplies both a small representative and a return within one block.
  have same : ∀ i j, i < j → j < N → label x A H L i = label x A H L j →
      deficit x s K j ≤ deficit x s K i := by
    intro i j lt hj eq
    unfold label at eq
    split at eq <;> split at eq <;> simp only [reduceCtorEq,Sum.inl.injEq,Prod.mk.injEq,
      Sum.inr.injEq] at eq
    · rename_i gi gj
      have low := Nat.div_mul_le_self i L
      have high := Nat.lt_div_mul_add (a := j) len
      rw [← eq.1] at high
      have total : i+(j-i) = j := Nat.add_sub_of_le lt.le
      have slice := p.slice i (j-i) (by omega)
      have endMatch := gj.spec.2
      rw [← eq.2] at endMatch
      have h := slice.return_bound (K := K) (by simp [offsets]) (by omega) (by omega) test
        precise (by unfold enough at precise; omega) gi.spec.1 gi.spec.2
        (by simpa only [fromTime,total] using endMatch)
      simp only [offsets,total] at h
      have splitCost := cost_split x K i (j-i)
      rw [total] at splitCost
      have := p.mono i j lt.le hj.le
      unfold deficit
      omega
    · omega
  have h := label_bound (label x A H L) (deficit x s K) N
    (by simp [deficit,cost,start]) rise same
  have := labels_card x A H L N
  unfold deficit at h
  omega

end Collatz.Triples
