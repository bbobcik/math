module

public import Triples.Marked
import Mathlib.Tactic.Linarith

/-!
# Scores after reaching a distinguished origin (Section 8)

The recurrence determines the whole remaining rational template.
Agreement at H bits pays at least the template cost in any wider
observation. Starting at 2743, the partial weight is nonnegative.
-/

@[expose] public section
namespace Collatz.Triples.InversePath
open Grid
variable {x a s : ℕ → ℕ} {N H K : ℕ}

/-- Restore the common denominator 805 before applying the signed transition results.
-/
theorem scaled_step (h : InversePath x s a H N) (d : Diagram x s N)
    {i : ℕ} (hi : i+1 < N) : SignedStep (-35*(a i : ℤ)) (-35*(a (i+1) : ℤ))
      (s (i+1)-s i) := by
  refine ⟨by have := (h.eligible _ hi).odd; omega,by have := d.rise i hi.le; omega,?_⟩
  have e := h.step i hi
  zify at e
  linarith

/-- Once a magnitude agrees with a checked template, propagate the agreement and
charge the corresponding rows of the actual path. -/
theorem template_cost (h : InversePath x s a H N) (d : Diagram x s N)
    (wide : 24 ≤ H) (size : H ≤ K) {t : ℕ} (ht : t < N)
    (r : ℕ → Template) (ok : ∀ i, Checked (r i) (r (i+1)))
    (init : -35*(a t : ℤ) = (r 0).z) :
    cost x K t + charges r (N-t) ≤ cost x K N := by
  have follow : ∀ j, t+j < N → -35*(a (t+j) : ℤ) = (r j).z := by
    intro j hj
    induction j with
    | zero => exact init
    | succ j ih =>
      have step := h.scaled_step d (by omega : t+j+1 < N)
      rw [ih (by omega)] at step
      obtain ⟨_,odd,pos,eq,_⟩ := ok j
      exact (step.unique ⟨odd,pos,eq⟩).2
  have total : ∀ j, t+j ≤ N → cost x K t + charges r j ≤ cost x K (t+j) := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have lt : t+j < N := by omega
      have m : Matches (x (t+j)) (r j).z H := by
        rw [← follow j lt]
        have e := Int.ModEq.mul_left 35 (negative_word (q := 23) (h.obs _ lt))
        simpa [Matches,← mul_assoc,neg_mul] using e
      have cmp := copies_mono (x (t+j)) size
      rw [(ok j).copies_eq wide m] at cmp
      rw [← Nat.add_assoc,cost,charges,prefixSum]
      have prev := ih lt.le
      unfold charges at prev
      omega
  simpa [Nat.add_sub_of_le ht.le] using total (N-t) (by omega)

/-- Complete turns pay the mean exactly. The remainder check also compares each prefix
from phase zero with the target. -/
theorem cycle_cost (j : ℕ) :
    4*j ≤ 3*charges negRow j ∧ target j ≤ charges negRow j := by
  have base : ∀ i : Fin 12, 4*i.val ≤ 3*charges negRow i ∧
      target i ≤ charges negRow i := by decide +kernel
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < 12
    · exact base ⟨j,small⟩
    have e : charges negRow (j-12+12) = charges negRow (j-12)+16 :=
      period_sum (fun i => (negRow i).charge) (fun i => by rw [neg_period]) (j-12)
    have f := target_turn (j-12)
    rw [Nat.sub_add_cancel (by omega)] at e f
    have := ih (j-12) (by omega)
    omega

/-- Separate the two exceptional origins, which admit direct template comparisons.
Every other marked start contradicts a prefix inequality. -/
theorem from_small (h : InversePath x s a H N) (cert : OriginCertificate)
    (d : Diagram x s N) (start : s 0 = 0) (wide : 24 ≤ H) (size : H ≤ K)
    {M : ℕ} (room : M+85 < N) (phase : ∃ j, a M = magnitude j)
    (sl : ∀ t ≤ M+85, 2^(s t) ≤ 3^t) (small : a 0 < 2^22) :
    target N ≤ cost x K N := by
  obtain ⟨u,_,hu,endAt⟩ := h.visit (by omega) phase
  have options := (h.classified cert (Nat.zero_le u) hu endAt small).2
  rcases options with first | second | bad
  · have cmp := h.template_cost d wide size (by omega : 0 < N) exactRow exact_checked
      (by rw [first]; decide)
    simpa [cost,(exact_totals N).2] using cmp
  · have cmp := h.template_cost d wide size (by omega : 0 < N) negRow neg_checked
      (by rw [second]; decide)
    exact (cycle_cost N).2.trans (by simpa [cost] using cmp)
  · have no := h.no_fall d (t := 0) (k := 69) (by omega) (fun i hi => sl i (by omega))
    simp only [start,pow_zero] at no
    simp [no] at bad

end Collatz.Triples.InversePath
