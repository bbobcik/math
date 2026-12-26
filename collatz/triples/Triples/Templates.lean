module

public import Triples.Excursions

/-!
# The two rational templates (Sections 2 and 3)

All numerators here use denominator 805. Index zero of the negative
cycle is −2743/23, and the two-step approach starts at −2451/23.
Index zero of the positive cycle is 23/5. A row is certified by its
next gap, signed equation, count at 24 bits and a safe remaining tail.
-/

@[expose] public section
namespace Collatz.Triples

/-- Magnitudes of the possible nonpositive tail numerators. The
entries are 805 times the surviving fractions in [0,1). -/
def phases : List ℕ :=
  [0,35,70,105,115,140,161,210,230,280,315,322,345,420,455,460,483,560,575,630,644,690]

/-- Every listed tail avoids a low triple and has another listed
tail after one bit has been removed. -/
theorem phase_step {a : ℤ} (h : a ∈ phases.map (fun b => -(b : ℤ))) :
    a%8 ≠ (-805 : ℤ)%8 ∧ strip 805 a ∈ phases.map (fun b => -(b : ℤ)) := by
  have check : (phases.map (fun b => -(b : ℤ))).all (fun v =>
      decide (v%8 ≠ (-805 : ℤ)%8) &&
      decide (strip 805 v ∈ phases.map (fun b => -(b : ℤ)))) = true := by decide +kernel
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp check _ h

/-- At width 24 the next possible new triple begins at position 22.
Checking the residual state there includes triples across the join. -/
def Safe (a : ℤ) := tail 805 a 22 ∈ phases.map (fun b => -(b : ℤ))

-- The phase list turns tail safety into a finite membership test.
instance (a : ℤ) : Decidable (Safe a) := by unfold Safe; infer_instance

/-- Once the safety condition holds at width 24, increasing the width introduces no
further hits. -/
theorem Safe.stable {a : ℤ} (h : Safe a) (K : ℕ) (large : 24 ≤ K) :
    score 805 a K = score 805 a 24 := by
  have good : ∀ i ≥ 22, tail 805 a i ∈ phases.map (fun b => -(b : ℤ)) := by
    intro i le
    induction i, le using Nat.le_induction with
    | base => exact h
    | succ i _ ih => exact (phase_step ih).2
  induction K, large using Nat.le_induction with
  | base => rfl
  | succ k le ih =>
    rw [score,ih]
    rw [ite_eq_right (fun e => (phase_step (good (k-2) (by omega))).1 e.2),Nat.add_zero]

/-- Raw integer fields of one row. -/
structure Template where
  z : ℤ
  gap : ℕ
  charge : ℕ

/-- One step, including the complete infinite count. -/
def Checked (a b : Template) : Prop :=
  a.z%2 = 1 ∧ b.z%2 = 1 ∧ 0 < a.gap ∧ 3*a.z+805 = 2^a.gap*b.z ∧
  score 805 a.z 24 = a.charge ∧ Safe a.z

-- Each template edge can now be checked by evaluation in the kernel.
instance (a b : Template) : Decidable (Checked a b) := by unfold Checked; infer_instance

/-- The order fixes the phase used in the slope and remainder tests. -/
def negRow (i : ℕ) : Template :=
  match i%12 with
  | 0 => ⟨-96005,1,3⟩
  | 1 => ⟨-143605,1,2⟩
  | 2 => ⟨-215005,1,4⟩
  | 3 => ⟨-322105,1,3⟩
  | 4 => ⟨-482755,2,1⟩
  | 5 => ⟨-361865,1,0⟩
  | 6 => ⟨-542395,2,1⟩
  | 7 => ⟨-406595,2,2⟩
  | 8 => ⟨-304745,1,0⟩
  | 9 => ⟨-456715,2,0⟩
  | 10 => ⟨-342335,3,0⟩
  | _ => ⟨-128275,2,0⟩

/-- Three steps with five divisions and one triple. -/
def posRow (i : ℕ) : Template :=
  match i%3 with
  | 0 => ⟨3703,1,0⟩
  | 1 => ⟨5957,2,0⟩
  | _ => ⟨4669,2,1⟩

/-- The two additional rows make the correction table attainable. -/
def exactRow : ℕ → Template
  | 0 => ⟨-85785,1,0⟩
  | 1 => ⟨-128275,2,0⟩
  | i+2 => negRow i

/-- Reduce the infinite negative template to twelve phases, including the edge closing
the turn. -/
theorem neg_checked (i : ℕ) : Checked (negRow i) (negRow (i+1)) := by
  have check : ∀ j : Fin 12, Checked (negRow j) (negRow (j.val+1)) := by decide +kernel
  have e : negRow i = negRow (i%12) := by simp [negRow]
  have f : negRow (i+1) = negRow (i%12+1) := by
    unfold negRow
    rw [show (i+1)%12 = (i%12+1)%12 by omega]
  rw [e,f]
  exact check ⟨_,Nat.mod_lt i (by decide)⟩

/-- Three checks cover the positive template and its transition back to phase zero. -/
theorem pos_checked (i : ℕ) : Checked (posRow i) (posRow (i+1)) := by
  have check : ∀ j : Fin 3, Checked (posRow j) (posRow (j.val+1)) := by decide +kernel
  have e : posRow i = posRow (i%3) := by simp [posRow]
  have f : posRow (i+1) = posRow (i%3+1) := by
    unfold posRow
    rw [show (i+1)%3 = (i%3+1)%3 by omega]
  rw [e,f]
  exact check ⟨_,Nat.mod_lt i (by decide)⟩

/-- Check the two approach rows separately before using the periodic verification for
the remaining rows. -/
theorem exact_checked (i : ℕ) : Checked (exactRow i) (exactRow (i+1)) := by
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | n+2 => exact neg_checked n

end Collatz.Triples
