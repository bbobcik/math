module

public import Triples.PrefixSlope
import Mathlib.Tactic.Linarith

/-!
# Consequences of a marked origin (Appendix B)

The running credit in the four-bit calculation is a lower bound
for the actual weight. A second recursion compares the two products
in the slope test. Its factors are the exact powers of two removed
by the given trajectory.
-/

@[expose] public section
namespace Collatz.Triples.InversePath
open Grid
variable {x a s : ℕ → ℕ} {N H K : ℕ}

/-- Along the path the executable successor agrees with the exact recurrence, even
though its subtraction is defined on all naturals. -/
theorem next_eq (h : InversePath x s a H N) {t : ℕ} (ht : t+1 < N) :
    neg23.next (a t) = a (t+1) := by
  change removeTwos (3*a t-23) = _
  rw [h.step t ht,Nat.add_sub_cancel,removeTwos_eq (h.eligible _ ht).odd]

/-- Iterate the successor only as far as the last available input. No step out of the
endpoint is needed. -/
theorem along (h : InversePath x s a H N) (t j : ℕ) (room : t+j < N) :
    Grid.run (a t) j = a (t+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run_step,ih (by omega),h.next_eq (by omega),Nat.add_assoc]

/-- The low four bits of the negative fraction over 23 are those of nine times the
magnitude. Every hit there survives at full width. -/
theorem four_le (h : InversePath x s a H N) (prec : 4 ≤ H) (size : H ≤ K)
    {t : ℕ} (ht : t < N) : four (a t) ≤ copies (x t) K := by
  have check : ∀ i : Fin 16, four i ≤ copies (9*i.val%16) 4 := by decide +kernel
  have e : four (a t%16) = four (a t) := by
    unfold four
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),Nat.mod_mod]
  have cmp : four (a t) ≤ copies (9*(a t%16)%16) 4 := e ▸ check ⟨_,Nat.mod_lt (a t) (by decide)⟩
  have d : 2^4 ∣ 23*(9*(a t%16)%16)+a t := by omega
  have m : 2^4 ∣ 23*x t+a t := (pow_dvd_pow 2 prec).trans (h.obs t ht)
  rw [score_eq (q := 23) (by decide) (negative_word d),
    ← score_eq (q := 23) (by decide) (negative_word m)] at cmp
  exact cmp.trans (copies_mono _ (prec.trans size))

/-- Turn a successful search into a visit to 2743 with a bound on the accumulated cost
deficit up to that visit. -/
theorem credit (h : InversePath x s a H N) (prec : 4 ≤ H) (size : H ≤ K)
    {t k c : ℕ} (room : t+k < N) (ok : reaches k (a t) c = true) :
    ∃ j, t ≤ j ∧ j ≤ t+k ∧ a j = 2743 ∧
      4*j + 3*cost x K t ≤ 3*cost x K j + 4*t + c := by
  induction k generalizing t c with
  | zero =>
    simp [reaches] at ok
    exact ⟨t,le_rfl,le_rfl,ok,by omega⟩
  | succ k ih =>
    simp only [reaches,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with eq | ⟨enough,go⟩
    · exact ⟨t,le_rfl,by omega,eq,by omega⟩
    rw [h.next_eq (by omega)] at go
    obtain ⟨j,lo,hi,eq,le⟩ := ih (t := t+1) (by omega) go
    rw [cost] at le
    have := h.four_le prec size (by omega : t < N)
    exact ⟨j,by omega,by omega,eq,by omega⟩

/-- The prefix inequalities exclude every fall detected by the finite test, including
one at the end of its search interval. -/
theorem no_fall (h : InversePath x s a H N) (d : Diagram x s N)
    {t k : ℕ} (room : t+k < N) (sl : ∀ i ≤ t+k, 2^(s i) ≤ 3^i) :
    falls k (a t) (3^t) (2^(s t)) = false := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have gap := d.rise t (by omega)
    have low := xor_low (h.eligible (t+1) (by omega)).odd (s (t+1)-s t)
    have enough := sl (t+1) (by omega)
    rw [falls,h.step t (by omega),Nat.add_sub_cancel]
    simp only [low,Nat.mul_div_cancel_left _ (by decide : 0 < 2),← pow_add,
      Nat.add_sub_of_le gap.le,Nat.mul_div_cancel_left _ (by positivity : 0 < (2 : ℕ)^(s (t+1)-s t)),
      ← pow_succ' (3 : ℕ),decide_eq_false (not_lt.mpr enough),Bool.false_or]
    exact ih (t := t+1) (by omega) (fun i hi => sl i (by omega))


/-- The selected phase gives a visit to 2743 within one turn. -/
theorem visit (h : InversePath x s a H N) {M : ℕ} (room : M+12 < N)
    (phase : ∃ j, a M = magnitude j) : ∃ u, M ≤ u ∧ u < N ∧ a u = 2743 := by
  obtain ⟨j,e⟩ := phase
  have check : ∀ i : Fin 12, Grid.run (magnitude i) ((12-i.val)%12) = 2743 := by
    decide +kernel
  let k := (12-j%12)%12
  refine ⟨M+k,by omega,by unfold k; omega,?_⟩
  rw [← h.along M k (by unfold k; omega),e]
  simpa only [k,magnitude,negRow,Nat.mod_mod] using check ⟨j%12,by omega⟩

/-- Apply completeness on the portion from t to the selected visit.
The tested magnitude at t may have been reached from above the cutoff. -/
theorem classified (h : InversePath x s a H N) (cert : OriginCertificate)
    {t u : ℕ} (le : t ≤ u) (hu : u < N) (endAt : a u = 2743) (low : a t < 2^22) :
    reaches 85 (a t) 245 = true ∧
      (a t = 2451 ∨ a t = 2743 ∨ falls 69 (a t) 1 1 = true) := by
  have hit : Grid.run (a t) (u-t) = 2743 := by
    rw [h.along t (u-t) (by omega),Nat.add_sub_of_le le,endAt]
  have yes := must_mark cert low hit (by
    intro i hi
    rw [h.along _ _ (by omega)]
    have ok := h.eligible (t+i) (by omega)
    exact ⟨ok.odd,ok.mask⟩)
  have ok := h.eligible t (by omega)
  have odd := ok.odd
  have test := Sieve.checked _ _ _ cert (a t/2) (by omega) (by omega)
  simpa [originTest,show 2*(a t/2)+1 = a t by omega,ok.mask,yes,or_assoc] using test

end Collatz.Triples.InversePath
