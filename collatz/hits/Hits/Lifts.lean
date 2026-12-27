module

public import Hits.Bits
import Mathlib.Tactic.Linarith

/-! # Excursions above an arbitrary threshold

Paper V's lifting lemma for diagrams leaves a free lower bound on
the start. Retain it when excluding coincidences of two cuts.
-/

@[expose] public section
namespace Collatz.Hits
open Triples Real

theorem largeLift (s : ℕ → ℕ) (N K M : ℕ) (start : s 0 = 0)
    (inc : ∀ i < N, s i < s (i+1))
    (slopes : ∀ i, 0 < i → i ≤ N → 2^(s i) ≤ 3^i)
    (pos : 0 < K) (z : ℤ) (odd : z%2 = 1) :
    ∃ x, Excursion x N ∧ Diagram x s N ∧ M < x 0 ∧ 3 ∣ x 0 ∧ Matches (x N) z K := by
  obtain ⟨x,p,big,mult,last⟩ :=
    lift_diagram s N (max M (4^N*2^(s N))) K inc pos z odd
  have ab := p.above start slopes
  have le : ∀ i ≤ N, x 0 ≤ x i := by
    intro i hi
    by_cases zero : i = 0
    · rw [zero]
    exact (ab i (by omega) hi).le
  have huge := (max_lt_iff.mp big).2
  have hp : 1 < x 0 := lt_of_le_of_lt (by positivity : 0 < 4^N*2^(s N)) huge
  refine ⟨x,⟨⟨p.odd 0 (by omega),hp,fun i hi => hp.trans_le (le i hi.le),
    fun i hi => ⟨p.odd _ hi,_,Nat.sub_pos_of_lt (inc i hi),p.gap i hi⟩,
    ?_,le _ le_rfl⟩,ab⟩,p,(max_lt_iff.mp big).1,mult,last⟩
  intro i j lt hi eq
  obtain ⟨e,aff,bound,positive⟩ := p.affine i (j-i) (by omega)
  rw [Nat.add_sub_of_le lt.le,aligned,aligned,← eq,← Nat.mul_assoc] at aff
  have posE := positive (by omega)
  have diff : 3^(j-i)*2^s i < 2^s j :=
    Nat.lt_of_mul_lt_mul_right (by omega : 3^(j-i)*2^s i*x i < 2^s j*x i)
  have low := Nat.mul_le_mul_right (x i) diff
  rw [Nat.succ_mul] at low
  have high := Nat.mul_le_mul_right (2^(s N))
    (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : j-i ≤ N))
  have := le i (by omega)
  omega

/-- Total halvings through cut i, with the change at cut a. -/
def budget (a i : ℕ) := i + (i-a)

theorem prefixSlope {a N i : ℕ} (h : (2-slope)*N ≤ (a : ℝ)) (hi : i ≤ N) :
    2^budget a i ≤ 3^i := by
  have b : (budget a i : ℝ) ≤ slope*i := by
    unfold budget
    rcases le_total i a with le|le
    · rw [Nat.sub_eq_zero_of_le le, Nat.add_zero]
      exact le_mul_of_one_le_left (by positivity) (by linarith [slope_bounds.1])
    rw [Nat.cast_add, Nat.cast_sub le]
    have w := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi : (i : ℝ) ≤ N)
      (show 0 ≤ 2-slope by linarith [slope_bounds.2])
    linarith
  have lp : 0 < log 2 := log_pos (by norm_num)
  have eq : slope*log 2 = log 3 := div_mul_cancel₀ _ lp.ne'
  have logs : log ((2 : ℝ)^(budget a i)) ≤ log ((3 : ℝ)^i) := by
    rw [log_pow,log_pow,← eq,← mul_assoc,mul_comm (i : ℝ)]
    exact mul_le_mul_of_nonneg_right b lp.le
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp logs

end Collatz.Hits
