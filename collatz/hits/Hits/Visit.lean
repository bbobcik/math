module

public import Hits.Peak

/-! # From a checked initial range to a bound after any visit -/

@[expose] public section
namespace Collatz.Hits
open Triples

variable {x : ℕ → ℕ} {n M b i k : ℕ}

private theorem smaller (p : Path x n) (odd : ∀ j ≤ n, x j % 2 = 1)
    (ih : ∀ j ≤ n, x j < b → x n ≤ M)
    (i : ℕ) (hi : i ≤ n) (g : ℕ)
    (h : dropTest b M k (2^g*x i) = true) : x n ≤ M := by
  induction k generalizing i g with
  | zero => simp [dropTest] at h
  | succ k recH =>
    rw [dropTest] at h
    split at h
    · exact ih i hi (lt_of_le_of_lt (Nat.le_mul_of_pos_left (x i) (by positivity : 0 < 2^g)) ‹2^g*x i < b›)
    cases g with
    | succ g =>
      rw [pow_succ',mul_assoc] at h
      simp only [Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      exact recH i hi g h
    | zero =>
      simp only [pow_zero,one_mul,odd i hi, Nat.one_ne_zero, ite_false,
        Bool.and_eq_true,decide_eq_true_eq] at h
      rcases hi.eq_or_lt with rfl|lt
      · exact h.1
      obtain ⟨_,g,hg,e⟩ := p.step i lt
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
      rw [e,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      exact recH (i+1) lt j h.2

private theorem rangeTest (h : peaks M k i = true) (j : ℕ) (a : i ≤ j) (b : j < i+k) :
    dropTest (2*j+3) M 400 (2*j+3) = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [peaks,Bool.and_eq_true] at h
    rcases a.eq_or_lt with rfl|lt
    · exact h.1
    exact ih h.2 lt (by omega)

private theorem blockTest (h : blocks M k = true) (j : ℕ) (b : j < k*1024) :
    dropTest (2*j+3) M 400 (2*j+3) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [blocks,Bool.and_eq_true] at h
    rcases lt_or_ge j (k*1024) with lt|le
    · exact ih h.2 lt
    exact rangeTest h.1 j le (by omega)

theorem visit (p : Path x n)
    (test : ∀ j < k, dropTest (2*j+3) M 400 (2*j+3) = true)
    (a : i ≤ n) (small : x i < 2*k+3) : x n ≤ M := by
  have odd (j : ℕ) (hj : j ≤ n) : x j % 2 = 1 := by
    cases j with
    | zero => exact p.odd
    | succ j => exact (p.step j hj).1
  suffices ∀ b, b < 2*k+3 → ∀ i ≤ n, x i = b → x n ≤ M from this _ small i a rfl
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro bound j hj eq
    apply smaller (b := b) (k := 400) p odd (fun l hl low => ih _ low (by omega) l hl rfl) j hj 0
    have := odd j hj
    have := p.live j hj
    have e : b = 2*((b-3)/2)+3 := by omega
    rw [pow_zero,one_mul,eq]
    exact e.symm ▸ test ((b-3)/2) (by omega)

theorem visit7 (p : Path x n) (a : i < n) (small : x i < 7000) : x n ≤ 2717873 :=
  visit (k := 3499) p (fun j => rangeTest peak7 j (by omega)) a.le (by omega)

theorem visit17 (p : Path x n) (a : i < n) (small : x i < 131072) : x n ≤ 827370449 :=
  visit (k := 64*1024) p (blockTest peak17) a.le (by omega)

end Collatz.Hits
