module

public import Hits.Scan
public import Hits.Departure

/-! # Coverage of the positive-prefix searches

The cut before the first gap belongs to the word. Each additional
operation prepends a gap to the reversed list. -/

@[expose] public section
namespace Collatz.Hits
open Triples

inductive Word (s : ℕ → ℕ) (i : ℕ) : ℕ → List ℕ → Prop
  | start : Word s i i []
  | step {j w g} : Word s i j w → s (j+1) = s j+g → Word s i (j+1) (g::w)

def Positive (f : ℕ → ℤ) (i j : ℕ) := ∀ k, i < k → k ≤ j → f i < f k

variable {x s p : ℕ → ℕ} {f : ℕ → ℤ} {N i j a b c g : ℕ} {w : List ℕ}

theorem Word.len (v : Word s i j w) : i+w.length = j := by
  induction v with
  | start => simp
  | step _ _ ih => rw [List.length_cons,← Nat.add_assoc,ih]

theorem Positive.shorter (v : Positive f i j) {k : ℕ} (a : k ≤ j) :
    Positive f i k := fun l h e => v l h (e.trans a)

theorem last_min (f : ℕ → ℤ) (i j : ℕ) (ord : i ≤ j) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ f k ≤ f i ∧ Positive f k j := by
  induction j,ord using Nat.le_induction with
  | base => exact ⟨i,le_rfl,le_rfl,le_rfl,fun _ _ _ => by omega⟩
  | succ j _ ih =>
    obtain ⟨k,l,r,v,h⟩ := ih
    rcases le_or_gt (f (j+1)) (f k) with e|e
    · exact ⟨j+1,by omega,le_rfl,e.trans v,fun _ _ _ => by omega⟩
    refine ⟨k,l,by omega,v,fun m u a => ?_⟩
    rcases a.eq_or_lt with rfl|lt
    · exact e
    exact h m u (by omega)

theorem allGaps_ok {z : ℕ → Bool} {n : ℕ} (h : allGaps z n = true)
    (l : 0 < g) (r : g ≤ n) : z g = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allGaps,Bool.and_eq_true] at h
    rcases r.eq_or_lt with rfl|lt
    · exact h.1
    exact ih h.2 (by omega)

def Gain (x s : ℕ → ℕ) (f : ℕ → ℤ) (a b c : ℕ) :=
  ∀ j, f (j+1) = f j+c-(a:ℤ)*((s (j+1):ℤ)-s j)-(b:ℤ)*indicator (x j) 49

theorem q_gain (x s : ℕ → ℕ) : Gain x s (score x s) 1 1 2 := by
  intro j
  unfold score
  rw [count]
  push_cast
  ring

theorem r_gain (x s : ℕ → ℕ) : Gain x s (weight x s) 7 10 16 := by
  intro j
  unfold weight score
  rw [count]
  push_cast
  ring

theorem Word.bound (v : Word s i j w) (d : Diagram x s N) (top : j ≤ N)
    (gain : Gain x s f a b c) (pos : Positive f i j) (h : ℕ) :
    f j-f i+1 ≤ (scan a b c (x j%2^h) h w : ℤ) := by
  induction v generalizing h with
  | start => simp [scan]
  | @step j w g old eq ih =>
    have step := d.gap j top
    rw [eq,Nat.add_sub_cancel_left] at step
    let k := min 49 (h+g)
    have earlier := ih (by omega) (pos.shorter (by omega)) k
    have order := old.len
    have prev : f i ≤ f j := by
      rcases (show i ≤ j by omega).eq_or_lt with e|e
      · rw [e]
      exact (pos j e (by omega)).le
    have hit := mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (visible_le (x j) k (min_le_left _ _))) (Int.natCast_nonneg b)
    have last := gain j
    rw [eq] at last
    push_cast at last
    rw [add_sub_cancel_left] at last
    have := pos (j+1) (by omega) le_rfl
    rw [scan]
    dsimp only
    rw [inverse step h]
    unfold k at earlier hit
    split_ifs <;> omega

end Collatz.Hits
