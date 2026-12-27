module

public import Hits.Clock
import Mathlib.Tactic.Linarith

/-! # Prescribing the first fall by a finite list of gaps -/

@[expose] public section
namespace Collatz.Hits
open Triples

/-- All cuts before T are strictly above the start, excluding cut zero.
Even the terminal value is greater than one. -/
structure Fall (x : ℕ → ℕ) (T : ℕ) : Prop where
  odd : x 0 % 2 = 1
  live : ∀ i ≤ T, 1 < x i
  step : ∀ i < T, Step (x i) (x (i+1))
  above : ∀ i, 0 < i → i < T → x 0 < x i
  below : x T < x 0
  distinct : ∀ i j, i < j → j ≤ T → x i ≠ x j

theorem Fall.path {x : ℕ → ℕ} {T N : ℕ} (p : Fall x T) (lt : N < T) : Path x N := by
  refine ⟨p.odd,fun i hi => p.live i (by omega),fun i hi => p.step i (by omega),?_⟩
  by_cases z : N = 0
  · rw [z]
  exact (p.above N (by omega) lt).le

/-- A large start makes the positive affine error smaller than
the loss at the terminal cut. All earlier coefficients are at least one. -/
theorem fallLift (s : ℕ → ℕ) (T K M : ℕ) (start : s 0 = 0) (first : s 1 = 1)
    (time : 0 < T) (inc : ∀ i < T, s i < s (i+1))
    (slopes : ∀ i < T, (s i : ℝ) ≤ Triples.slope*i)
    (loss : Triples.slope*T < (s T : ℝ))
    (pos : 0 < K) (z : ℤ) (odd : z%2 = 1) :
    ∃ x, Fall x T ∧ Diagram x s T ∧ M < x 0 ∧ x 0 % 12 = 3 ∧ Matches (x T) z K := by
  obtain ⟨x,p,big,mult,last⟩ :=
    lift_diagram s T (max M (4^T*2^(s T))) K inc pos z odd
  have huge := (max_lt_iff.mp big).2
  have ab (i : ℕ) (hi : 0 < i) (lt : i < T) : x 0 < x i := by
    obtain ⟨e,eq,_,large⟩ := p.affine 0 i (by omega)
    simp only [aligned,Nat.zero_add,start,pow_zero,one_mul] at eq
    have cmp := Nat.mul_le_mul_right (x 0) ((power_compare _ _).mpr (slopes i lt))
    exact Nat.lt_of_mul_lt_mul_left (show 2^(s i)*x 0 < 2^(s i)*x i by have := large hi; omega)
  have le (i : ℕ) (lt : i < T) : x 0 ≤ x i := by
    by_cases zero : i = 0
    · rw [zero]
    exact (ab i (by omega) lt).le
  obtain ⟨e,eq,bound,_⟩ := p.affine 0 T (by omega)
  simp only [aligned,Nat.zero_add,start,pow_zero,one_mul] at eq
  have below : x T < x 0 := by
    have lt : 3^T < 2^s T := lt_of_not_ge fun h => loss.not_ge ((power_compare _ _).mp h)
    have w := Nat.mul_le_mul_right (x 0) lt
    rw [Nat.succ_mul] at w
    exact Nat.lt_of_mul_lt_mul_left (show 2^s T*x T < 2^s T*x 0 by omega)
  refine ⟨x,⟨p.odd 0 (by omega),?_,fun i hi =>
    ⟨p.odd _ hi,_,Nat.sub_pos_of_lt (inc i hi),p.gap i hi⟩,ab,below,?_⟩,
    p,(max_lt_iff.mp big).1,p.start_class start first time mult,last⟩
  · intro i hi
    have high : 2^s T < x 0 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4^T)).trans_lt huge
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · have h := Nat.le_mul_of_pos_left (x 0) (by positivity : 0 < 3^i)
      exact Nat.lt_of_mul_lt_mul_left (show 2^s i*1 < 2^s i*x i by rw [Nat.mul_one]; omega)
    exact lt_of_le_of_lt (by positivity : 0 < 2^s T) high |>.trans_le (le i lt)
  · intro i j lt hi same
    have lower := le i (by omega)
    have hj : j < T := by
      by_contra! h
      have : j = T := by omega
      subst j
      omega
    obtain ⟨u,aff,small,positive⟩ := p.affine i (j-i) (by omega)
    rw [Nat.add_sub_of_le lt.le,aligned,aligned,← same,← Nat.mul_assoc] at aff
    have posE := positive (by omega)
    have diff : 3^(j-i)*2^s i < 2^s j :=
      Nat.lt_of_mul_lt_mul_right (by omega : 3^(j-i)*2^s i*x i < 2^s j*x i)
    have low := Nat.mul_le_mul_right (x i) diff
    rw [Nat.succ_mul] at low
    have high := Nat.mul_le_mul_right (2^(s T))
      (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : j-i ≤ T))
    omega

end Collatz.Hits
