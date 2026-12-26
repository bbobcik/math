module

public import Triples.Returns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite reduction of the lower mean (Section 4)

The precision for any one band depends on its lower cut. Iterate the
choice only finitely many times, then take N and K above the same
fixed threshold. All rounding losses are included. The only remaining
cycle input is stated explicitly in the theorem.
-/

@[expose] public section
namespace Collatz.Triples

/-- Block length at a chosen reciprocal error E. -/
def duration (E A : ℕ) := E*(capacity A+1)

/-- Select all precisions before looking at any observed path. -/
private theorem band_sequence (tests : ∀ A L, ∃ P, CycleTest A L P) (E : ℕ) :
    ∃ B : ℕ → ℕ, StrictMono B ∧ 100*E+40 ≤ B 0 ∧
      ∀ j, 50*E+E*capacity (B j) ≤ B (j+1) ∧
      ∃ P, CycleTest (B j) (duration E (B j)) P ∧
        enough (B j) (duration E (B j)) P ≤ B (j+1) := by
  choose prec test using tests
  let next := fun A => A+1+(50*E+E*capacity A)+enough A (duration E A) (prec A (duration E A))
  let B : ℕ → ℕ := Nat.rec (100*E+40) (fun _ A => next A)
  have succ : ∀ j, B (j+1) = next (B j) := fun _ => rfl
  refine ⟨B,strictMono_nat_of_lt_succ (fun j => ?_),le_rfl,?_⟩
  · rw [succ]
    unfold next
    omega
  · intro j
    rw [succ]
    exact ⟨by unfold next; omega,_,test _ _,by unfold next; omega⟩

/-- A complete block pays at most N/E in total for its labels when
summed over the complete blocks. The last one is paid separately. -/
private theorem count_labels {N E A b : ℕ} (size : 50*E+E*capacity A ≤ N)
    (miss : E*b ≤ 50*E+2*N) :
    E*((N/duration E A+1)*capacity A+b) ≤ 4*N := by
  have cmp : N/duration E A*(E*capacity A) ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left E (Nat.le_succ _))).trans
      (Nat.div_mul_le_self N (duration E A))
  linarith

/-- The factor 100/E can be made arbitrarily small. For the drift
argument S_N≤2N is enough here. Paths costing more than 2N are
already above the target mean and need no band selection. -/
theorem finite_mixed (tests : ∀ A L, ∃ P, CycleTest A L P) (E : ℕ) (pos : 0 < E) :
    ∃ M : ℕ, ∀ (N K : ℕ) (x s : ℕ → ℕ), M ≤ N → M ≤ K →
      Diagram x s N → s 0 = 0 → s N ≤ 2*N → cost x K N ≤ 2*N →
      E*(61*N) ≤ E*(3*cost x K N+36*s N)+100*N := by
  obtain ⟨B,inc,first,bands⟩ := band_sequence tests E
  refine ⟨B (5406*E)+100*E+30,?_⟩
  intro N K x s size room p start divs cheap
  obtain ⟨j,hj,miss⟩ := p.choose_band divs cheap pos inc first room
  obtain ⟨budget,P,test,precise⟩ := bands j
  have le : B (j+1) ≤ B (5406*E) := inc.monotone hj
  have count := count_labels (budget.trans (by omega : B (j+1) ≤ N)) miss
  have bound := p.deficit_bound start (by unfold duration; positivity) test precise
    (by omega : B (j+1) ≤ K)
  linarith [Nat.mul_le_mul_left E bound]

end Collatz.Triples
