module

public import Triples.LargeOrigin
public import Triples.Threshold
import Mathlib.Tactic.Linarith

/-!
# Exact wide minimum and threshold exponent (Theorem 1.2 and Corollary 1.3)

The quantifiers are uniform over widths and over the minimizing
input. First choose the cutoff M for the last exceptional input,
then the precision to handle all possible inverse histories of that
length. Only now require N to be sufficiently large.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Filter Topology Real

/-- All twelve corrections, for each fixed exponent above one half. -/
theorem wide_exact : EventualTable := by
  intro ε pos
  -- Fix the lock time first. It bounds every trial numerator, so the detection width
  -- can be chosen independently of the minimizing path.
  obtain ⟨M,lock⟩ := locked graphs_checked pos
  obtain ⟨P,detect⟩ := detect69 (radius M) (4*M+32)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (2^(2*(M+85))*radius M)
    (by decide : (1 : ℕ) < 2)
  obtain ⟨W,width⟩ := power_large (show 0 < 1/2+ε by linarith)
    (show (0 : ℝ) ≤ 2*(P+b+24 : ℕ) by positivity)
  refine ⟨W+M+86,?_⟩
  intro N K big wide
  have prec : P+b+24 ≤ K/2 := by
    have e := (width N (by omega)).trans_le wide
    have : 2*(P+b+24) < K := by exact_mod_cast e
    omega
  -- The lift supplies more than one direction of the equality. It puts a minimizer
  -- below the cost ceiling required by the lock theorem.
  have upper := table_upper N K (by omega)
  apply le_antisymm upper
  obtain ⟨x,path,eq⟩ := attained N K
  rw [← eq] at upper ⊢
  obtain ⟨s,d,start⟩ := path.toSegment.diagram
  have same := lock N K (by omega) wide (by omega) x s path d upper
  obtain ⟨a,h,small,phase⟩ := history_of_lock path d start (by omega : M < N)
    (by omega : 24 ≤ K/2) (by omega : K/2 ≤ K) (detect _ (by omega)) same
  -- Only the first M steps and the finite search beyond them need the slope test. The
  -- rest of the path is already on the cycle.
  have high : 2^(2*(M+85))*a 0 < 2^(K/2) :=
    (Nat.mul_le_mul_left _ small).trans_lt
      (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have sl := h.slopes path d start (by omega : M+85 < N) high
  -- The graph rules out origins outside the enumeration. The enumeration then gives
  -- the sharp remainder term, which the mean alone cannot recover.
  have low := h.necessary_small d start (by omega) (by omega : K/2 ≤ K) (by omega)
    phase sl high upper
  exact h.from_small InversePath.origins_checked d start (by omega) (by omega)
    (by omega) phase sl low

/-- The twelve remainder corrections form a bounded family. Dividing by the length
removes their contribution to the limiting mean. -/
theorem wide_limit {ε : ℝ} (pos : 0 < ε) (K : ℕ → ℕ)
    (wide : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(1/2+ε) ≤ K n) :
    Tendsto (fun n => mean n (K n)) atTop (𝓝 upperMean) :=
  wide_of_table wide_exact pos K wide

/-- Eventual existence is part of the conclusion because the first
width is totalized by zero when there is no qualifying observation. -/
theorem threshold_exponent {u : ℝ} (lo : lowerMean < u) (hi : u < upperMean) :
    (∀ᶠ n : ℕ in atTop, ∃ K, u ≤ mean n K) ∧
    Tendsto (fun n : ℕ => log (threshold u n)/log n) atTop (𝓝 (1/2 : ℝ)) :=
  exponent_of_table wide_exact lo hi

end Collatz.Triples
