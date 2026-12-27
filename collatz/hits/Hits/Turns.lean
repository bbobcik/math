module

public import Hits.Rows

/-! # Counting the phase-two construction through its measured cut -/

@[expose] public section
namespace Collatz.Hits
open Triples

/-- b initial ones, c copies of the insertion (c is zero or one),
then as many turns of 1,2,2 as needed. -/
def schedule (b c i : ℕ) :=
  i + if i < b+3*c then i-b-1 else c + 2*(i-(b+3*c))/3

theorem increasing {b c : ℕ} (hc : c ≤ 1) (i : ℕ) :
    schedule b c i < schedule b c (i+1) := by
  unfold schedule
  split_ifs <;> omega

variable {b c T K : ℕ} {x : ℕ → ℕ}

private theorem previous (p : Diagram x (schedule b c) T) (i g : ℕ) {z w : ℕ}
    (hi : i < T) (gap : schedule b c (i+1)-schedule b c i = g)
    (ref : 3*z+135 = 2^g*w) (row : Row (x (i+1)) w K) : Row (x i) z K := by
  have e := p.gap i hi
  rw [gap] at e
  exact back e ref row

private theorem turn (p : Diagram x (schedule b c) T) (i : ℕ)
    (loc : ∃ j, i = b+3*c+3*j) (hi : i+3 ≤ T) (last : Row (x (i+3)) 621 K) :
    Row (x i) 621 K ∧ Row (x (i+1)) 999 K ∧ Row (x (i+2)) 783 K := by
  obtain ⟨j,hj⟩ := loc
  have h2 : Row (x (i+2)) 783 K :=
    previous p (i+2) 2 (by omega) (by unfold schedule; split_ifs <;> omega) (by decide) last
  have h1 : Row (x (i+1)) 999 K :=
    previous p (i+1) 2 (by omega) (by unfold schedule; split_ifs <;> omega) (by decide) h2
  exact ⟨previous p i 1 (by omega) (by unfold schedule; split_ifs <;> omega)
    (by decide) h1,h1,h2⟩

private theorem opening (p : Diagram x (schedule b c) T) (hc : c ≤ 1)
    (ht : b+3*c < T) (wide : 11 ≤ K) (last : Row (x (b+3*c)) 621 K) :
    count x K (b+3*c) = b+2*c := by
  have one (i : ℕ) (h : i ≤ b) : 3*x i+1 = 2*x (i+1) := by
    have e := p.gap i (by omega)
    rw [show schedule b c (i+1)-schedule b c i = 1 by
      unfold schedule; split_ifs <;> omega] at e
    exact e
  have front (i : ℕ) (hi : i ≤ b) : count x K i = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [count, ih (by omega), forced (by omega) (one i (by omega))
        (one (i+1) hi) (p.odd _ (by omega))]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
  · exact front b le_rfl
  have h2 : Row (x (b+2)) 369 K :=
    previous p (b+2) 1 (by omega) (by unfold schedule; split_ifs <;> omega) (by decide) last
  have h1 : Row (x (b+1)) 447 K :=
    previous p (b+1) 2 (by omega) (by unfold schedule; split_ifs <;> omega) (by decide) h2
  have h0 : Row (x b) 253 K :=
    previous p b 1 (by omega) (by unfold schedule; split_ifs <;> omega) (by decide) h1
  change count x K (b+3) = b+2
  rw [count,count,count,front b le_rfl,rowHit h0 wide (by decide),
    rowMiss h1 (by decide),rowHit h2 wide (by decide)]

/-- Exactly one hit per complete turn. The two measured rows
of the next turn both miss, even if the lift continues for many turns. -/
theorem turns_count (p : Diagram x (schedule b c) T) (hc : c ≤ 1)
    (v w : ℕ) (lt : v < w) (size : T = b+3*c+3*w) (wide : 11 ≤ K)
    (last : Row (x T) 621 K) :
    count x K (b+3*c+3*v+2) = b+2*c+v := by
  subst T
  have boundary (j : ℕ) (hj : j ≤ w) : Row (x (b+3*c+3*j)) 621 K := by
    induction hj using Nat.decreasingInduction with
    | self => exact last
    | of_succ j hj ih =>
      rw [show b+3*c+3*(j+1) = b+3*c+3*j+3 by omega] at ih
      exact (turn p _ ⟨j,rfl⟩ (by omega) ih).1
  have rows (j : ℕ) (hj : j < w) :=
    turn p (b+3*c+3*j) ⟨j,rfl⟩ (by omega)
      (by rw [show b+3*c+3*j+3 = b+3*c+3*(j+1) by omega]; exact boundary (j+1) hj :
        Row (x (b+3*c+3*j+3)) 621 K)
  have total (j : ℕ) (hj : j ≤ v) : count x K (b+3*c+3*j) = b+2*c+j := by
    induction j with
    | zero => exact opening p hc (by omega) wide (boundary 0 (by omega))
    | succ j ih =>
      obtain ⟨u,y,z⟩ := rows j (by omega)
      rw [show b+3*c+3*(j+1) = b+3*c+3*j+3 by omega,count,count,count,ih (by omega),
        rowMiss u (by decide),rowMiss y (by decide),rowHit z wide (by decide)]
      omega
  obtain ⟨u,y,_⟩ := rows v lt
  rw [count,count,total v le_rfl,rowMiss u (by decide),rowMiss y (by decide)]
  omega

end Collatz.Hits
