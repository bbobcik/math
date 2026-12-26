module

public import Triples.Continue
import Mathlib.Tactic.Linarith

/-!
# A single signed path and its small states (Section 7)

Apply the local estimate first at scale m and then at a fixed smaller
scale r. The first use ensures continuation. In the second use we
charge an expensive interval whenever the same representative is
too large for scale r. This avoids any equidistribution assumption.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- Uniform local input to the two applications. -/
def LocalBound (β c : ℝ) (M : ℕ) :=
  ∀ (m K H : ℕ) (x s : ℕ → ℕ), M ≤ m → Diagram x s (2*m) → s 0 = 0 →
    5*m < H → H+3*m+s (2*m) ≤ K → (cost x K (2*m) : ℝ) < c * mass β m →
    Good (x (2*m)) (5*m) H

/-- The suffix includes its endpoint. The signed equations themselves
are imposed only before that endpoint. -/
structure Suffix (x s : ℕ → ℕ) (N K m a : ℕ) : Prop where
  entry : 2*m ≤ a
  existsRow : a < N
  good : ∀ t, a ≤ t → t ≤ N → Good (x t) (5*m) (K/2)
  steps : ∀ t, a ≤ t → t < N → SignedStep
    (representative (x t) (5*m) (K/2)) (representative (x (t+1)) (5*m) (K/2))
    (s (t+1)-s t)

variable {x s : ℕ → ℕ} {N K m a M E : ℕ} {β c : ℝ}

/-- Compression of the input at the far end of an arbitrary interval. -/
theorem LocalBound.at_end (localEstimate : LocalBound β c M) (p : Diagram x s N)
    (wide : 256*m ≤ K) (mp : 0 < m) {r t : ℕ} (big : M ≤ r) (small : r ≤ m)
    (early : 2*r ≤ t) (late : t ≤ N) (spent : s t-s (t-2*r) ≤ K/8+25*m)
    (cheap : (cost (fromTime x (t-2*r)) K (2*r) : ℝ) < c * mass β r) :
    Good (x t) (5*r) (K/2) := by
  have eq := Nat.sub_add_cancel early
  have slice := p.slice (t-2*r) (2*r) (by omega)
  have h := localEstimate r K (K/2) _ _ big slice (by simp [offsets]) (by omega)
    (by rw [offsets,eq]; omega) cheap
  rwa [fromTime,eq] at h

/-- The large scale forces compatible representatives on all but
an initial segment of length at most 3N/E. -/
theorem wide_path (localEstimate : LocalBound β c M) (p : Diagram x s N)
    (divs : s N ≤ 2*N) (ep : 0 < E) (mp : 0 < m) (big : M ≤ m)
    (time : 8*E*m ≤ N) (wide : 256*E*m ≤ K)
    (cheap : (cost x K N : ℝ) < c * mass β m) :
    ∃ a, E*a ≤ 3*N ∧ Suffix x s N K m a := by
  have le : 256*m ≤ K := by linarith [Nat.mul_le_mul_right m ep]
  obtain ⟨a,ha,lt,bound,initial⟩ := early_entry p divs ep mp time (by linarith)
  have good := continue_good p le mp ha initial (fun t ht time' spent =>
    localEstimate.at_end p le mp big le_rfl ht time' spent
      (lt_of_le_of_lt (Nat.cast_le.mpr (cost_block _ _ _ _ _ (by omega))) cheap))
  exact ⟨a,bound,ha,lt,good,fun t h l =>
    good_step p le mp l (good _ h l.le) (good _ (by omega) l)⟩

/-- All visits above the smaller bound, after the initial margin. -/
def largeRows (x : ℕ → ℕ) (N K m a r : ℕ) :=
  (range N).filter fun t => a+2*m ≤ t ∧
    2^(5*r) < |representative (x t) (5*m) (K/2)|

/-- A low-cost interval at the second scale would recover a smaller
representative of the same residue. Both sizes fit under K/2. -/
theorem Suffix.expense {t r : ℕ} (path : Suffix x s N K m a)
    (localEstimate : LocalBound β c M) (p : Diagram x s N)
    (wide : 256*m ≤ K) (mp : 0 < m) (big : M ≤ r) (small : r ≤ m)
    (h : t ∈ largeRows x N K m a r) :
    c * mass β r ≤ (cost (fromTime x (t-2*r)) K (2*r) : ℝ) := by
  obtain ⟨mem,early,large⟩ := mem_filter.mp h
  have time := mem_range.mp mem
  have spent := (path.good (t-2*r) (by omega) (by omega)).divisions
    (t := t) p wide mp (by omega) time.le (by omega)
  by_contra! cheap
  obtain ⟨z,lo,matchAt⟩ := localEstimate.at_end p wide mp big small (by omega) time.le
    (by omega) cheap
  obtain ⟨hi,other⟩ := (path.good t (by omega) time.le).spec
  have lim : (2 : ℤ)^(5*r) ≤ 2^(5*m) := pow_le_pow_right₀ (by decide) (by omega)
  have room : (2 : ℤ)^(5*m+2) ≤ 2^(K/2) := pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_add] at room
  have eq := signed_unique (Int.ModEq.trans (Int.ModEq.symm matchAt) other)
    ((abs_sub _ _).trans_lt (by linarith [show (0 : ℤ) < 2^(5*m) by positivity]))
  rw [← eq] at large
  exact (not_lt.mpr lo) large

end Collatz.Triples
