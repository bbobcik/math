module

public import Hits.Futures
public import Hits.Size

/-! # The last measured inputs

The phase-table score is a difference of two consecutive potentials.
A loss cannot be recovered within a full number of turns.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

def after (p : ℕ) := if p = 0 then 0 else if p = 3 then 1 else p+1
def potential (p : ℕ) : ℤ := if p < 2 then 0 else 1
def numer (p : ℕ) := if p = 0 then 5 else if p = 1 then 23 else if p = 2 then 37 else 29

/-- The extra gaps after N are needed only to read six bits
at the last measured input. -/
structure Run (s p : ℕ → ℕ) (t N : ℕ) : Prop where
  phase : ∀ i, t ≤ i → i ≤ N+2 → p i ≤ 3
  advance : ∀ i, t ≤ i → i < N+2 → p (i+1) = after (p i)
  gap : ∀ i, t ≤ i → i < N+2 → s (i+1) = s i + gapOf (p i)

variable {x s p : ℕ → ℕ} {t N : ℕ}

private theorem cases4 {i : ℕ} (h : i ≤ 3) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem Run.bits (r : Run s p t N) (d : Diagram x s (N+10))
    (i : ℕ) (lo : t ≤ i) (hi : i < N) :
    (p i = 0 ∧ x i%64 = 1) ∨ (p i = 1 ∧ x i%64 = 43) ∨
    (p i = 2 ∧ x i%64 = 33) ∨ (p i = 3 ∧ x i%64 = 57) := by
  have row (j : ℕ) (l : t ≤ j) (u : j < N+2) :
      3*x j+1 = 2^gapOf (p j)*x (j+1) := by
    have e := d.gap j (by omega)
    rw [r.gap j l u, Nat.add_sub_cancel_left] at e
    exact e
  have a := row i lo (by omega)
  have b := row (i+1) (by omega) (by omega)
  have c := row (i+2) (by omega) (by omega)
  have odd := d.odd (i+3) (by omega)
  rw [r.advance (i+1) (by omega) (by omega),r.advance i lo (by omega)] at c
  rw [r.advance i lo (by omega)] at b
  rw [Nat.add_assoc i 1 1] at b
  rw [Nat.add_assoc i 2 1] at c
  norm_num at b c
  rcases cases4 (r.phase i lo (by omega)) with h|h|h|h <;>
    norm_num [h,after,gapOf] at a b c ⊢ <;> omega

def adjusted (x s p : ℕ → ℕ) (i : ℕ) := score x s i-potential (p i)

theorem Run.row (r : Run s p t N) (d : Diagram x s (N+10))
    (i : ℕ) (lo : t ≤ i) (hi : i < N) :
    adjusted x s p (i+1) ≤ adjusted x s p i ∧
    (adjusted x s p (i+1) = adjusted x s p i → p i = 3 ∨ indicator (x i) 49 = 0) := by
  unfold adjusted score
  rw [count,r.gap i lo (by omega),r.advance i lo (by omega)]
  rcases r.bits d i lo hi with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,last⟩
  all_goals norm_num [h,after,gapOf,potential]
  all_goals try omega
  have u : Triples.hit (x i) 3 = true := by rw [hit_iff]; norm_num; omega
  have v : indicator (x i) 49 ≠ 0 := fun e => (miss_iff _ _).mp e 3 (by decide) u
  omega

theorem Run.mono (r : Run s p t N) (d : Diagram x s (N+10))
    {i j : ℕ} (lo : t ≤ i) (ord : i ≤ j) (hi : j ≤ N) :
    adjusted x s p j ≤ adjusted x s p i := by
  induction j,ord using Nat.le_induction with
  | base => exact le_rfl
  | succ j a ih => exact (r.row d j (by omega) hi).1.trans (ih (by omega))

theorem Run.clean (r : Run s p t N) (d : Diagram x s (N+10))
    (i k : ℕ) (lo : t+k ≤ i) (hi : i < N)
    (eq : adjusted x s p (i+1) = adjusted x s p (i+1-k)) :
    Clean (p i) (x i) k := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      have u := (r.row d (i+1) (by omega) hi)
      have v := r.mono d (by omega : t ≤ i+1-k) (by omega : i+1-k ≤ i+1) (by omega)
      rw [show i+1+1-(k+1) = i+1-k by omega] at eq
      have prev : prior (p (i+1)) = p i := by
        rw [r.advance i (by omega) (by omega)]
        rcases cases4 (r.phase i (by omega) (by omega)) with h|h|h|h <;> rw [h] <;> decide
      have a := d.gap i (by omega)
      rw [r.gap i (by omega) (by omega),Nat.add_sub_cancel_left] at a
      rw [Clean,prev]
      exact ⟨u.2 (by have := u.1; omega),x i,a,ih i (by omega) (by omega) (by have := u.1; omega)⟩

private def debt (p : ℕ) := if p = 1 then 2 else if p = 3 then 1 else 0

/-- The debt drops by two at gap one and rises by one at each
of the next two gaps. Its range bounds any partial turn. -/
theorem Run.pattern (r : Run s p t N) (ht : t ≤ N) :
    Pattern s (fun i => numer (p i)) t N := by
  constructor
  · intro i l u
    rcases cases4 (r.phase i l (by omega)) with h|h|h|h <;> rw [h] <;> decide
  · intro i l u
    rw [r.advance i l (by omega),r.gap i l (by omega),Nat.add_sub_cancel_left]
    rcases cases4 (r.phase i l (by omega)) with h|h|h|h <;> rw [h] <;> decide
  · suffices ∀ i, t ≤ i → i ≤ N → s i ≤ s t+2*(i-t) from this N ht le_rfl
    intro i l u
    induction i,l using Nat.le_induction with
    | base => omega
    | succ i h ih =>
      rw [r.gap i h (by omega)]
      specialize ih (by omega)
      unfold gapOf
      split <;> omega
  · intro i l u
    have est (j : ℕ) (lj : t ≤ j) (uj : j ≤ N) :
        5*(N-j)+3*s j+debt (p N) ≤ 3*s N+debt (p j) := by
      induction uj using Nat.decreasingInduction with
      | self => omega
      | of_succ j hj ih =>
        specialize ih (by omega)
        rw [r.advance j lj (by omega),r.gap j lj (by omega)] at ih
        rcases cases4 (r.phase j lj (by omega)) with h|h|h|h <;>
          norm_num [h,debt,after,gapOf] at ih ⊢ <;> omega
    have := est i l u
    have h : debt (p i) ≤ 2 := by unfold debt; split_ifs <;> decide
    omega

theorem Run.repeat3 (r : Run s p t N) (i : ℕ) (l : t ≤ i) (h : i+3 ≤ N) :
    p (i+3) = p i := by
  rw [r.advance (i+2) (by omega) (by omega),r.advance (i+1) (by omega) (by omega),
    r.advance i l (by omega)]
  rcases cases4 (r.phase i l (by omega)) with e|e|e|e <;> rw [e] <;> decide

theorem Run.future (r : Run s p t N) (d : Diagram x s (N+10))
    (len : t+42 ≤ N) (full : score x s N = 1)
    (last : score x s (N-1) ≤ 1) (previous : score x s (N-30) ≤ 1) :
    Future s N := by
  have cycle (j : ℕ) (h : j ≤ 10) : p (N-3*j) = p N := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := r.repeat3 (N-3*(j+1)) (by omega) (by omega)
      rw [show N-3*(j+1)+3 = N-3*j by omega] at a
      exact a.symm.trans (ih (by omega))
  have eq : adjusted x s p N = adjusted x s p (N-30) := by
    have h := r.mono d (by omega : t ≤ N-30) (by omega : N-30 ≤ N) le_rfl
    unfold adjusted at *
    rw [show p (N-30) = p N from cycle 10 le_rfl] at h ⊢
    omega
  have clean := r.clean d (N-1) 30 (by omega) (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]; exact eq)
  have lastBits := r.bits d (N-1) (by omega) (by omega)
  have ne : p (N-1) ≠ 3 := by
    intro bad
    have a := (r.row d (N-1) (by omega) (by omega)).1
    unfold adjusted at a
    rw [r.advance (N-1) (by omega) (by omega),bad,Nat.sub_add_cancel (by omega : 1 ≤ N)] at a
    norm_num [potential,after] at a
    omega
  have out := future_of_clean (a := N-1)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]; exact d) clean (by tauto)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)] at out

end Collatz.Hits
