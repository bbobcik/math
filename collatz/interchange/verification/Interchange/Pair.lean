module

public import Interchange.Crossing
public import Interchange.Restart

/-! Align arbitrary durations by a signed time offset. A negative
visitor index means absence. Every lemma using an actual visitor step
requires presence. The constant saving is nonpositive when the
original odd budget is respected. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Trial InverseTree

structure Pair where
  n : ℕ
  x : ℕ
  lag : ℤ
  saving : ℤ

namespace Pair

variable (p : Pair)
def valid := 0 < p.x ∧ p.x < p.n ∧ p.saving ≤ 0
def present (i : ℕ) := 0 ≤ (i:ℤ)+p.lag
def clock (i : ℕ) := ((i:ℤ)+p.lag).toNat
def k (i : ℕ) := (odds p.n i:ℤ) - odds p.x (p.clock i) + p.saving
def pairAt (i : ℕ) := state (p.k i) (height p.n i) (height p.x (p.clock i))
def joint (i : ℕ) := p.k i = 0 ∧ height p.n i = height p.x (p.clock i)

theorem later {i j : ℕ} (a : p.present i) (le : i ≤ j) : p.present j := by
  unfold present at *
  omega

theorem clock_add {i : ℕ} (a : p.present i) (r : ℕ) : p.clock (i+r) = p.clock i+r := by
  unfold present at a
  unfold clock
  omega

theorem joint_iff (i : ℕ) :
    p.joint i ↔ (p.pairAt i).k = 0 ∧ (p.pairAt i).z = 0 := by
  unfold joint pairAt state
  simp only [and_congr_right_iff]
  intro h
  simp [h,factor,sub_eq_zero]

theorem budget {i : ℕ} (h : p.valid) :
    ↑(odds p.x (p.clock i)) + p.k i ≤ (odds p.n i:ℤ) := by
  have := h.2.2
  unfold k
  omega

theorem visit_of_joint {i : ℕ} (h : p.valid) (e : p.joint i) :
    visit p.n i p.x (p.clock i) := by
  obtain ⟨eq,hit⟩ := e
  have := p.budget (i := i) h
  exact ⟨h.1,h.2.1,hit,by omega⟩

theorem advance {i : ℕ} (a : p.present i) (l : ℕ) :
    (p.pairAt i).advance (forwardBits l (height p.n i)) = p.pairAt (i+l) := by
  unfold pairAt
  rw [along,p.clock_add a,height_add,height_add p.x]
  unfold k
  rw [p.clock_add a,odds_add,odds_add p.x]
  congr 1
  omega

theorem drift {i j : ℕ} (a : p.present i) (le : i ≤ j) :
    p.k i - ↑(j-i : ℕ) ≤ p.k j ∧ p.k j ≤ p.k i + ↑(j-i : ℕ) := by
  have e := (p.pairAt i).drift (forwardBits (j-i) (height p.n i))
  rw [p.advance a,Nat.add_sub_of_le le,forwardBits_length] at e
  exact e

theorem tracks_on {i l : ℕ} {w : Word} (a : p.present (i+l))
    (h : realizes (height p.n i) w) : tracks w l (fun s => p.pairAt (i+s)) := by
  intro x u v e le
  subst w
  rw [List.append_assoc] at h
  have r := (split_word.mp (split_word.mp h).2).1
  have bits := r.2
  rw [← height_add] at bits
  dsimp only
  conv => lhs; rhs; rw [← bits]
  rw [p.advance (p.later a (Nat.add_le_add_left le i)),add_assoc]

/-- At a genuine match, the gap is the difference of the two
counts on their remaining suffixes. -/
def ofVisit (n t x s : ℕ) : Pair :=
  ⟨n,x,(s:ℤ)-t,(odds x s:ℤ)-odds n t⟩

theorem valid_visit {n t x s : ℕ} (v : visit n t x s) : (ofVisit n t x s).valid :=
  ⟨v.1,v.2.1,sub_nonpos.mpr (Int.ofNat_le.mpr v.2.2.2)⟩

theorem joint_visit {n t x s : ℕ} (v : visit n t x s) : (ofVisit n t x s).joint t := by
  have he : (ofVisit n t x s).clock t = s := by unfold clock ofVisit; dsimp; omega
  unfold joint k
  rw [he]
  exact ⟨by unfold ofVisit; dsimp; omega,v.2.2.1⟩

theorem present_visit (n t x s i j : ℕ) (h : i ≤ t) (b : j ≤ s) (e : t-i = s-j) :
    (ofVisit n t x s).present i ∧ (ofVisit n t x s).clock i = j := by
  unfold present clock ofVisit
  dsimp
  omega

end Pair
end Collatz.Interchange
