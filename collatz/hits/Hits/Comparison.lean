module

public import Hits.Sharp
public import Hits.Powers
import Mathlib.Tactic.Linarith

/-! # Reductions for the two universal assertions

The power separation, the lower bound on inputs and the restrictions
on the final gaps are explicit hypotheses of the comparison below.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

variable {x s : ℕ → ℕ} {N K : ℕ}

/-- The choice of cumulative halving counts requires no distinctness. -/
theorem Path.diagram (p : Path x N) : ∃ s, Diagram x s N ∧ s 0 = 0 := by
  have pick : ∀ i < N, ∃ g, 0 < g ∧ 3*x i+1 = 2^g*x (i+1) :=
    fun i hi => (p.step i hi).2
  choose! g hg eq using pick
  let s := fun i => ∑ j ∈ Finset.range i, g j
  refine ⟨s,diagram_of_gaps p.odd ?_,by simp [s]⟩
  intro i hi
  have e : s (i+1) = s i + g i := Finset.sum_range_succ _ _
  rw [e,Nat.add_sub_cancel_left]
  exact ⟨(p.step i hi).1,by have := hg i hi; omega,eq i hi⟩

def score (x s : ℕ → ℕ) (n : ℕ) : ℤ := 2*(n:ℤ)-s n-count x 49 n

/-- At a small count the two non-strict bounds must both be sharp. -/
theorem squeeze (pos : 0 < N) (wide : 49 ≤ K) (few : count x K N ≤ target N)
    (divisions : s N ≤ clock N) (localBound : score x s N ≤ 1) :
    count x K N = target N ∧ count x 49 N = target N ∧
      s N = clock N ∧ score x s N = 1 := by
  have := split_clock pos
  have := mono x N wide
  unfold score at *
  omega

/-- The arithmetic reduction in Lemma 4.1. Beyond length 123 the
weight bound suffices irrespective of intermediate coefficients. -/
theorem weight_test (long : 124 ≤ N) (divisions : s N ≤ clock N)
    (weight : 7*score x s N+3*((N:ℤ)-count x 49 N)-N ≤ 110) :
    target N ≤ count x 49 N := by
  have pos : 0 < N := by omega
  have a := (region pos).2
  unfold rho at a
  have b := mul_lt_mul_of_pos_right slope_range.1 (by positivity : 0 < (N:ℝ))
  have l : 19*N < 12*clock N + 12 := by
    exact_mod_cast (show 19*(N:ℝ) < 12*clock N+12 by linarith)
  have := split_clock pos
  unfold score at weight
  omega

/-- A power comparison at precision H is enough for strict descent
when each input is at least H. This is the arithmetic condition
to be justified at long lengths by separation of the two powers. -/
theorem fall_of_power {H : ℕ} (p : Diagram x s N) (start : s 0 = 0)
    (pos : 0 < x 0) (high : ∀ i < N, H ≤ x i)
    (sep : (3*H+1)^N < H^N*2^(clock N+1))
    (loss : Triples.slope*N < (s N:ℝ)) : x N < x 0 := by
  have lt : clock N < s N :=
    (Nat.floor_lt (mul_nonneg (by linarith [slope_range.1]) (by positivity))).mpr loss
  have a := sep.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lt))
  have h := (envelope p start high N le_rfl).trans_lt (Nat.mul_lt_mul_of_pos_right a pos)
  unfold aligned at h
  rw [← mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- The final gap table supplies these four lower bounds. Earlier
falls followed by rises do not affect the common-cut comparison. -/
structure Future (s : ℕ → ℕ) (n : ℕ) : Prop where
  one : s n+2 ≤ s (n+1)
  four : s n+7 ≤ s (n+4)
  seven : s n+12 ≤ s (n+7)
  ten : s n+17 ≤ s (n+10)
  bounded : ∀ j < 10, s (n+j+1) ≤ s (n+j)+4

theorem Future.loss (p : Future s N) (pos : 0 < N) (total : s N = clock N) :
    Triples.slope*(N+deadline N:ℕ) < (s (N+deadline N):ℝ) := by
  have cast (j k : ℕ) (e : deadline N = j) (h : s N+k ≤ s (N+j))
      (cost : rho N < k-Triples.slope*(j:ℝ)) :
      Triples.slope*(N+deadline N:ℕ) < (s (N+deadline N):ℝ) := by
    rw [e,Nat.cast_add]
    rw [total] at h
    have r : (clock N:ℝ)+k ≤ s (N+j) := by exact_mod_cast h
    unfold rho at cost
    linarith
  rcases records pos with ⟨e,h⟩|⟨e,_,h⟩|⟨e,_,h⟩|⟨e,_,h⟩ <;> unfold delta at h
  · exact cast 1 2 e p.one (by norm_num; linarith)
  · exact cast 4 7 e p.four (by norm_num; linarith)
  · exact cast 7 12 e p.seven (by norm_num; linarith)
  · exact cast 10 17 e p.ten (by norm_num; linarith)

/-- Algebraic continuation at one cannot mask a stopped orbit:
four halvings per step allow at most forty over the ten steps. -/
theorem Future.live (p : Future s N) (d : Diagram x s (N+10))
    (big : 2^50 < x 0) (endpt : x 0 ≤ x N) (j : ℕ) (hj : j ≤ 10) :
    x 0 < 2^50*x (N+j) ∧ 1 < x (N+j) := by
  have le : x 0 ≤ 2^(4*j)*x (N+j) := by
    induction j with
    | zero => simpa
    | succ i ih =>
      have step := d.gap (N+i) (by omega)
      have bound := p.bounded i (by omega)
      have h := Nat.mul_le_mul_right (x (N+i+1))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show s (N+i+1)-s (N+i) ≤ 4 by omega))
      rw [Nat.mul_succ,pow_add,mul_assoc,← Nat.add_assoc N i 1]
      exact (ih (by omega)).trans (Nat.mul_le_mul_left _ (by omega))
  have nz := d.odd (N+j) (by omega)
  have t := le.trans_lt (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 4*j < 50))
    (by omega : 0 < x (N+j)))
  exact ⟨t,by omega⟩

/-- If the final gap table, size estimates and separation hold,
the common cut exists on the stopped path and is strictly below
the initial value. No assertion about an earlier dip is needed. -/
theorem deadline_of_estimates (p : Path x N) (pos : 0 < N)
    (d : Diagram x s (N+10)) (initial : s 0 = 0)
    (total : s N = clock N) (gaps : Future s N) (big : 2^50 < x 0)
    (high : ∀ i < N, x 0 ≤ 2^50*x i)
    (sep : let H := x 0 / 2^50
           (3*H+1)^(N+deadline N) < H^(N+deadline N)*2^(clock (N+deadline N)+1)) :
    (∀ i ≤ N+deadline N, 1 < x i) ∧ x (N+deadline N) < x 0 := by
  have limit : deadline N ≤ 10 := by unfold deadline; split_ifs <;> decide
  have future := gaps.live d big p.endpoint
  constructor
  · intro i hi
    rcases le_total i N with h|h
    · exact p.live i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (future j (by omega)).2
  have part : Diagram x s (N+deadline N) :=
    ⟨fun i h => d.odd i (by omega),fun i j h l => d.mono i j h (by omega),
      fun i h => d.rise i (by omega),fun i h => d.step i (by omega)⟩
  apply fall_of_power part initial (by omega) _ sep (gaps.loss pos total)
  intro i hi
  by_cases lt : i < N
  · have := high i lt
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
  have := (future j (by omega)).1
  omega

end Collatz.Hits
