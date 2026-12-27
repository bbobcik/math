module

public import Hits.Correction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Summing the additions on expanding and contracting intervals

Compare corresponding terms one block apart. In either direction
the entire sum is at most twice the cost of the larger end block.
-/

@[expose] public section
namespace Collatz.Hits
open Real Triples
noncomputable section

def mass (x : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => mass x k + 18000/(x k:ℝ)

variable {x s : ℕ → ℕ} {N a b L : ℕ}

theorem mass_cost (d : Diagram x s N) (l : a ≤ b) (h : b ≤ N) (high : High x a b) :
    (err x s b-err x s a)*54000 ≤ mass x b-mass x a ∧
    mass x b-mass x a ≤ (b:ℝ)-a := by
  induction b,l using Nat.le_induction with
  | base => simp
  | succ k lo ih =>
    obtain ⟨u,v⟩ := ih (by omega) (fun i r t => high i r (by omega))
    have low : (18000:ℝ) ≤ x k := by exact_mod_cast high k lo (by omega)
    have pos : 0 < (x k:ℝ) := by linarith
    have up := (div_le_one pos).mpr low
    have step := (err_step d h).2
    rw [mass,Nat.cast_succ]
    have eq : 1/(3*(x k:ℝ))*54000 = 18000/(x k:ℝ) := by field_simp; ring
    constructor <;> linarith

theorem block_sum (d : Diagram x s N) (l : a ≤ b) (h : b ≤ N) (high : High x a b)
    (direction : (∀ i, a ≤ i → i+L < b → 2*x i ≤ x (i+L)) ∨
      (∀ i, a ≤ i → i+L < b → 2*x (i+L) ≤ x i)) :
    (err x s b-err x s a)*54000 ≤ 2*(L:ℝ) := by
  apply (mass_cost d l h high).1.trans
  by_cases small : b < a+L
  · have m := (mass_cost d l h high).2
    have c : (b:ℝ) ≤ a+L := by exact_mod_cast small.le
    linarith
  have cmp (i j : ℕ) (pos : a ≤ i) (hi : i < b) (e : 2*x i ≤ x j) :
      2*(18000/(x j:ℝ)) ≤ 18000/(x i:ℝ) := by
    have u : (18000:ℝ) ≤ x i := by exact_mod_cast high i pos hi
    have v : 2*(x i:ℝ) ≤ x j := by exact_mod_cast e
    have p : 0 < (x i:ℝ) := by linarith
    have q : 0 < (x j:ℝ) := by linarith
    field_simp
    linarith
  have endeq : b-L+L = b := by omega
  have e : ((b-L:ℕ):ℝ)+L = b := by exact_mod_cast endeq
  rcases direction with up|down
  · have shift (j : ℕ) (lo : a ≤ j) (r : j+L ≤ b) :
        2*(mass x (j+L)-mass x (a+L)) ≤ mass x j-mass x a := by
      induction j,lo using Nat.le_induction with
      | base => simp
      | succ j lj ih =>
        have p := ih (by omega)
        have u := cmp j (j+L) lj (by omega) (up j lj (by omega))
        rw [show j+1+L = j+L+1 by omega,mass.eq_2 x (j+L),mass.eq_2 x j]
        linarith
    have first := (mass_cost d (by omega : a ≤ a+L) (by omega)
      (fun i li ri => high i li (by omega))).2
    have last := (mass_cost d (by omega : b-L ≤ b) h
      (fun i li ri => high i (by omega) ri)).1
    have z := err_mono d (by omega : b-L ≤ b) h
    have p := shift (b-L) (by omega) (by omega)
    rw [endeq] at p
    push_cast at first
    linarith
  have shift (j : ℕ) (lo : a ≤ j) (r : j+L ≤ b) :
      2*(mass x j-mass x a) ≤ mass x (j+L)-mass x (a+L) := by
    induction j,lo using Nat.le_induction with
    | base => simp
    | succ j lj ih =>
      have p := ih (by omega)
      have u := cmp (j+L) j (by omega) (by omega) (down j lj (by omega))
      rw [show j+1+L = j+L+1 by omega,mass.eq_2 x j,mass.eq_2 x (j+L)]
      linarith
  have last := (mass_cost d (by omega : b-L ≤ b) h
    (fun i li ri => high i (by omega) ri)).2
  have first := (mass_cost d (by omega : a ≤ a+L) (by omega)
    (fun i li ri => high i li (by omega))).1
  have z := err_mono d (by omega : a ≤ a+L) (by omega)
  have p := shift (b-L) (by omega) (by omega)
  rw [endeq] at p
  linarith

end
end Collatz.Hits
