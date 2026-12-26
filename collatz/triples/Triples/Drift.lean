module

public import Triples.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The cost of the added one (Section 4)

The endpoint comparison gives a coarse bound of two divisions per
step. For the limiting budget we also use distinctness. Below a fixed
threshold there are only finitely many distinct inputs, and above it
the logarithmic correction is uniformly small.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset Real

/-- The limiting division budget per input. -/
def slope : ℝ := log 3 / log 2

/-- The two proposed means, expressed with one choice of logarithm. -/
def lowerMean : ℝ := 25/3 - 12*(slope-1)
/-- Mean cost of the negative cycle, which pays sixteen units in twelve rows. -/
def upperMean : ℝ := 4/3

variable {x s : ℕ → ℕ} {N : ℕ}

/-- The coarser estimate needs no distinctness. -/
theorem Segment.coarse (p : Segment x N) (d : Diagram x s N) (start : s 0 = 0) :
    s N ≤ 2*N := by
  have bound : ∀ i ≤ N, aligned x s i ≤ 2^(2*i)*x 0 := by
    intro i hi
    induction i with
    | zero => simp [aligned,start]
    | succ i ih =>
      have one := p.before i hi
      have le : 2^(s i) ≤ aligned x s i :=
        Nat.le_mul_of_pos_right _ (by omega : 0 < x i)
      rw [d.step i hi,show 2*(i+1) = 2*i+2 by omega,pow_add]
      linarith [ih (by omega)]
  have endLe := Nat.mul_le_mul_left (2^(s N)) p.endpoint
  have powLe := Nat.le_of_mul_le_mul_right (endLe.trans (bound N le_rfl))
    (by have := p.start; omega : 0 < x 0)
  exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp powLe

/-- The correction for a single step is bounded by the reciprocal
of the input. This deliberately leaves a factor of three unused. -/
private theorem correction {u : ℝ} (pos : 0 < u) :
    log (3*u+1) ≤ log 3 + log u + 1/u := by
  have e : 3*u+1 = 3*u*(1+1/(3*u)) := by field_simp
  rw [e,log_mul (by positivity) (by positivity),log_mul (by positivity) pos.ne']
  have h := log_le_sub_one_of_pos (by positivity : 0 < 1+1/(3*u))
  have le : 1/(3*u) ≤ 1/u := by gcongr; linarith
  linarith

/-- Telescoping cancels the logarithms of the internal states. -/
theorem Segment.log_budget (p : Segment x N) (d : Diagram x s N) (start : s 0 = 0) :
    (s N : ℝ)*log 2 ≤ N*log 3 + ∑ i ∈ range N, 1/(x i : ℝ) := by
  let v := fun i => (s i : ℝ)*log 2 + log (x i)
  have row : ∀ i ∈ range N, v (i+1)-v i ≤ log 3 + 1/(x i : ℝ) := by
    intro i hi
    have lt := mem_range.mp hi
    have old : (0 : ℝ) < x i := by exact_mod_cast (show 0 < x i by have := p.before i lt; omega)
    have new : (0 : ℝ) < x (i+1) := by
      exact_mod_cast (show 0 < x (i+1) by have := d.odd (i+1) lt; omega)
    have e : 3*(x i : ℝ)+1 = 2^(s (i+1)-s i)*(x (i+1) : ℝ) := by
      exact_mod_cast d.gap _ lt
    have h := correction old
    rw [e,log_mul (by positivity) new.ne',log_pow,Nat.cast_sub (d.rise i lt).le] at h
    unfold v
    linarith
  have all := sum_le_sum row
  rw [sum_range_sub,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at all
  have lp : (0 : ℝ) < x 0 := by exact_mod_cast (show 0 < x 0 by have := p.start; omega)
  have last := log_le_log lp (Nat.cast_le.mpr p.endpoint)
  unfold v at all
  rw [start,Nat.cast_zero] at all
  linarith

/-- Each of the values below R can occur at most once. -/
theorem Segment.small_inputs (p : Segment x N) (R : ℕ) :
    ((range N).filter fun i => x i < R).card ≤ R := by
  conv => rhs; rw [← card_range R]
  apply card_le_card_of_injOn x (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
  intro i hi j hj eq
  have il := mem_range.mp (mem_filter.mp hi).1
  have jl := mem_range.mp (mem_filter.mp hj).1
  rcases lt_trichotomy i j with l | e | g
  · exact (p.distinct i j l jl eq).elim
  · exact e
  · exact (p.distinct j i g il eq.symm).elim

/-- Split the logarithmic error at a fixed integer threshold. -/
theorem Segment.reciprocals (p : Segment x N) (R : ℕ) (pos : 0 < R) :
    ∑ i ∈ range N, 1/(x i : ℝ) ≤ R + N*(1/(R : ℝ)) := by
  have cmp : ∀ i ∈ range N, 1/(x i : ℝ) ≤
      (if x i < R then (1 : ℝ) else 0) + 1/(R : ℝ) := by
    intro i hi
    split
    · have h : (1 : ℝ) ≤ x i := by exact_mod_cast (p.before _ (mem_range.mp hi)).le
      exact (one_div_le_one_div_of_le (by norm_num) h).trans (by simp)
    · rename_i h
      rw [zero_add]
      exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (le_of_not_gt h))
  apply (sum_le_sum cmp).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,
    nsmul_eq_mul,mul_one]
  exact add_le_add_left (Nat.cast_le.mpr (p.small_inputs R)) _

/-- Uniform in the initial input. First choose R independently of N,
then absorb the finitely many small inputs by increasing N. -/
theorem drift {ε : ℝ} (pos : 0 < ε) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ x s, Segment x N → Diagram x s N → s 0 = 0 →
      (s N : ℝ) ≤ (slope+ε)*N := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  let a := ε*log 2/2
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨R,hr⟩ := exists_nat_gt (1/a)
  have rp : (0 : ℝ) < R := lt_trans (by positivity) hr
  have rs : 1/(R : ℝ) < a := (div_lt_iff₀ rp).mpr ((div_lt_iff₀ ap).mp hr |>.trans_eq (mul_comm _ _))
  obtain ⟨M,hm⟩ := exists_nat_gt (R/a)
  refine ⟨M,?_⟩
  intro N hn x s p d start
  have large := ((div_lt_iff₀ ap).mp (hm.trans_le (Nat.cast_le.mpr hn))).le
  have small := mul_le_mul_of_nonneg_left rs.le (Nat.cast_nonneg N)
  have err := p.reciprocals R (by exact_mod_cast rp)
  have budget := p.log_budget d start
  have base : slope*log 2 = log 3 := div_mul_cancel₀ _ lp.ne'
  apply le_of_mul_le_mul_right _ lp
  unfold a at large small
  linarith only [budget,err,large,small,congrArg (fun z => z*(N : ℝ)) base]

end Collatz.Triples
