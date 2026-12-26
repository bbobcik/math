module

public import Triples.LastInput
public import Triples.Limits
import Mathlib.Tactic.Linarith

/-!
# Cutting at the last exceptional input (Section 8)

The partial weight on the distinguished cycle is the difference
of two levels. Backwards induction keeps the allowance for the
next prefix independent of its length. Every truncated observation
is still an excursion. This is the use of the all-prefix condition.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples

/-- Partial sum of three times the charge minus four before this phase. Its net change
over a complete turn is zero. -/
def level (i : ℕ) := [0,5,7,15,20,19,15,14,16,12,8,4][i%12]?.getD 0

/-- Collect the local bounds needed to transfer a step and the level identity needed
to sum its cost. -/
theorem cycle_facts (j : ℕ) : level j ≤ 20 ∧
    level j+3*(negRow j).charge = level (j+1)+4 ∧
    (negRow j).gap ≤ 3 ∧ |(negRow j).z| ≤ 2^20 ∧ |3*(negRow j).z+805| < 2^24 := by
  have check : ∀ i : Fin 12, level i ≤ 20 ∧
      level i+3*(negRow i).charge = level (i.val+1)+4 ∧
      (negRow i).gap ≤ 3 ∧ |(negRow i).z| ≤ 2^20 ∧ |3*(negRow i).z+805| < 2^24 := by
    decide +kernel
  simpa only [level,negRow,Nat.mod_mod,Nat.mod_add_mod] using check ⟨j%12,by omega⟩

/-- Two successive matches must be adjacent phases. -/
theorem follow_cycle {x y g H i j : ℕ} (wide : 24 ≤ H) (odd : y%2 = 1)
    (pos : 0 < g) (step : 3*x+1 = 2^g*y)
    (a : Matches x (negRow i).z H) (b : Matches y (negRow j).z H) :
    g = (negRow i).gap ∧ (negRow (i+1)).z = (negRow j).z ∧ level (i+1) = level j := by
  obtain ⟨_,_,gap,_,room⟩ := cycle_facts i
  obtain ⟨_,w,s,m⟩ := (a.lower wide).advance odd pos step room
  obtain ⟨_,o,p,e,_⟩ := neg_checked i
  obtain ⟨rfl,rfl⟩ := s.unique ⟨o,p,e⟩
  have eq : (negRow (i+1)).z = (negRow j).z := signed_unique
    (Int.ModEq.trans (Int.ModEq.symm (m.lower (by omega : 21 ≤ 24-(negRow i).gap)))
      (b.lower (by omega))) (by
        have := (cycle_facts (i+1)).2.2.2.1
        have := (cycle_facts j).2.2.2.1
        simp only [abs_le,abs_lt] at *
        omega)
  have check : ∀ a b : Fin 12, (negRow a).z = (negRow b).z → level a = level b := by
    decide +kernel
  refine ⟨rfl,eq,?_⟩
  have test := check ⟨(i+1)%12,by omega⟩ ⟨j%12,by omega⟩
  simp only [level,negRow,Nat.mod_mod] at test eq ⊢
  exact test eq

/-- Use a fixed initial interval of length M, which can include
some rows already on the cycle. -/
theorem locked (verified : Graphs) {ε : ℝ} (pos : 0 < ε) :
    ∃ M : ℕ, ∀ N K : ℕ, M < N → (N : ℝ)^(1/2+ε) ≤ K → 24 ≤ K/2 →
    ∀ x s, Excursion x N → Diagram x s N → cost x K N ≤ target N →
    ∀ a, M ≤ a → a < N → OnCycle (x a) (K/2) ∧ 3*cost x K a ≤ 4*a+32 := by
  obtain ⟨M,select⟩ := last_input verified pos
  refine ⟨M,?_⟩
  intro N K big wide prec x s path diagram cheap
  have base := (target_error N).2
  -- Shortening the prefix preserves the width hypothesis but changes the available
  -- cost. Carry the phase level along with the match to bound that change.
  let rec back (a : ℕ) (ha : M ≤ a) (hn : a < N) : ∃ j, Matches (x a) (negRow j).z (K/2) ∧
      3*cost x K a ≤ 4*a+12+level j := by
    have next : a+1 < N → ∃ j, Matches (x (a+1)) (negRow j).z (K/2) ∧
        3*cost x K (a+1) ≤ 4*(a+1)+12+level j := by
      intro lt
      exact back (a+1) (by omega) lt
    -- First use the worst possible level. This coarse cap lets the last-input theorem
    -- identify the missing phase.
    have cap : 3*cost x K (a+1) ≤ 4*(a+1)+64 := by
      by_cases last : a+1 = N
      · rw [last]; omega
      obtain ⟨j,_,le⟩ := next (by omega)
      have := (cycle_facts j).1
      omega
    have width := (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr hn : ((a+1 : ℕ) : ℝ) ≤ N)
      (show 0 ≤ 1/2+ε by linarith)).trans wide
    obtain ⟨i,m⟩ := select (a+1) K (by omega) width x (path.prefix hn).toSegment cap
    change Matches (x a) (negRow i).z (K/2) at m
    refine ⟨i,m,?_⟩
    -- Now recover the sharper bound for this phase. Using only the coarse cap here
    -- would accumulate an error at every backward step.
    have bound : 3*cost x K (a+1) ≤ 4*(a+1)+12+level (i+1) := by
      by_cases last : a+1 = N
      · rw [last]; omega
      obtain ⟨j,b,le⟩ := next (by omega)
      have := diagram.rise a hn
      rw [(follow_cycle prec (diagram.odd _ hn) (by omega) (diagram.gap a hn) m b).2.2]
      exact le
    have cmp := copies_mono (x a) (show K/2 ≤ K by omega)
    rw [(neg_checked i).copies_eq prec m] at cmp
    rw [cost] at bound
    have := (cycle_facts i).2.1
    omega
  termination_by N-a
  intro a ha hn
  obtain ⟨j,m,le⟩ := back a ha hn
  exact ⟨⟨j,m⟩,by have := (cycle_facts j).1; omega⟩

end Collatz.Triples
