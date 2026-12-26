module

public import Triples.ReturnSlope
import Mathlib.Tactic.Linarith

/-!
# Telescoping the two certificates (Appendix A)

A periodic observation either pays the supporting line with a strict
excess over four thirds on a negative nonoptimal return, or includes
one of the optimal states. Neither test assumes the period is least.
-/

@[expose] public section
namespace Collatz.Triples.SignedReturn
open Grid
variable {z : ℕ → ℤ} {s x : ℕ → ℕ} {n K : ℕ}

/-- Two estimates for a closed walk. The first trades charge against gaps. The second
gives a strict excess over the cycle mean for negative walks avoiding the
distinguished cycle. -/
def Pays (z : ℕ → ℤ) (x s : ℕ → ℕ) (n K : ℕ) :=
  61*n ≤ 3*cost x K n + 36*(s n-s 0) ∧
  (z 0 < 0 → (∀ i < n, optimal (z i) = false) → 4*n < 3*cost x K n)

/-- A state with prohibitively many hits pays for the entire turn. -/
theorem costly {i : ℕ} (hi : i < n) (expensive : 61*n ≤ copies (x i) K) :
    Pays z x s n K := by
  have bound : ∀ j, i < j → copies (x i) K ≤ cost x K j := by
    intro j lt
    induction j,lt using Nat.le_induction with
    | base => rw [cost]; omega
    | succ j _ ih => rw [cost]; omega
  have := bound n hi
  constructor
  · omega
  · intros; omega

/-- Sum the two potential inequalities on the listed edges. Closure cancels both
boundary terms, leaving the estimates on actual charges. -/
theorem small_pay (h : SignedReturn z s n) (ready : ∀ i < n, ∃ r ∈ labels, r.src = z i)
    (wide : 24 ≤ K) (obs : ∀ i < n, Matches (x i) (z i) K) :
    Pays z x s n K := by
  -- The table uses 24 bits. Compare each row separately at that width before summing,
  -- since the observed inputs need not equal their signed representatives.
  have cmp : ∀ i < n, score 805 (z i) 24 ≤ copies (x i) K := by
    intro i hi
    rw [score_eq (by decide : (805 : ℤ)%2 = 1) (obs i hi)]
    exact score_mono _ _ wide
  constructor
  · have total : ∀ i ≤ n, (lookup (z i)).support + 61*i + 36*(s 0 : ℤ) ≤
        (lookup (z 0)).support + 3*(cost x K i : ℤ) + 36*(s i : ℤ) := by
      intro i hi
      induction i with
      | zero => simp [cost]
      | succ i ih =>
        have e := (Grid.charge (ready i hi) (h.step i hi)).2.1
        rw [cost]
        have := h.mono hi
        have := ih (by omega)
        have := cmp i hi
        omega
    have e := total n le_rfl
    rw [h.eq] at e
    omega
  · intro neg away
    have total : ∀ i ≤ n, (lookup (z i)).strict + 4001*i ≤
        (lookup (z 0)).strict + 3000*(cost x K i : ℤ) := by
      intro i hi
      induction i with
      | zero => simp [cost]
      | succ i ih =>
        have below : z i < 0 := of_decide_eq_true ((h.sign (by omega : i ≤ n)).symm.trans
          (decide_eq_true neg))
        have e := (Grid.charge (ready i hi) (h.step i hi)).2.2 below
        rw [away i hi] at e
        simp only [Bool.false_eq_true,ite_false] at e
        rw [cost]
        have := ih (by omega)
        have := cmp i hi
        omega
    have e := total n le_rfl
    rw [h.eq] at e
    have := h.pos
    omega

set_option maxRecDepth 4096 in
/-- Only the measured precision of a source needs to reach its height. -/
theorem large_pay (h : SignedReturn z s n) {d : Grid} {data : ℕ → ℕ}
    (cert : d.verified data = true) (first : d.Fits (z 0))
    (large : ∀ i < n, 2^(d.depth+1) ≤ d.mag (z i))
    (wide : ∀ i < n, height (d.mag (z i)) ≤ K)
    (obs : ∀ i < n, Matches (x i) (z i) K) :
    Pays z x s n K := by
  let v := fun i => d.value data (d.mag (z i))
  have edge : ∀ i < n, (d.negative = true → v (i+1)+4001 ≤ v i + 3000*copies (x i) K) ∧
      (d.negative = false → v (i+1)+4 ≤ v i + 3*copies (x i) K) := by
    intro i hi
    have a := h.fits first hi.le
    have b := h.fits first hi
    have step := (a.advance (h.step i hi) b.sign).2.1
    have odd := b.odd (h.odd hi)
    obtain ⟨_,pos,neg⟩ := edge_weight cert a.maskOK b.maskOK (a.odd (h.odd hi.le))
      (by omega) (large i hi) step (wide i hi) (a.transfer (obs i hi))
    exact ⟨neg,pos⟩
  -- The graph controls the cost relative to the gaps. The slope estimate supplies the
  -- independent constraint on their sum around this return.
  have slope := h.large_slope first large
  have final : v n = v 0 := by unfold v; rw [h.eq]
  cases e : d.negative with
  | false =>
    have total : ∀ i ≤ n, v i + 4*i ≤ v 0 + 3*cost x K i := by
      intro i hi
      induction i with
      | zero => simp [cost]
      | succ i ih =>
        have a := edge i hi
        simp [e] at a
        rw [cost]
        have := ih (by omega)
        omega
    have := total n le_rfl
    refine ⟨by omega,fun neg => ?_⟩
    have := first.sign
    simp [neg,e] at this
  | true =>
    have total : ∀ i ≤ n, v i + 4001*i ≤ v 0 + 3000*cost x K i := by
      intro i hi
      induction i with
      | zero => simp [cost]
      | succ i ih =>
        have a := edge i hi
        simp [e] at a
        rw [cost]
        have := ih (by omega)
        linarith only [a,this]
    have := total n le_rfl
    have := h.pos
    exact ⟨by omega,fun _ _ => by omega⟩

end Collatz.Triples.SignedReturn
