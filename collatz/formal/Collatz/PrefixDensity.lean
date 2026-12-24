module

public import Collatz.PrefixSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximating a stationary component by prefix densities

A dominated stationary component can be selected using a long
finite prefix. The error is uniform over all later cylinder tests.
The proof uses the bounded increasing second moment of the density.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Finset Filter Topology

/-- Compare a component q with its base p using one domination bound for all prefixes. -/
structure Component (B : ℕ) (p q : Law) (C : ℝ) : Prop where
  /-- Reference law on the bounded alphabet. -/
  base : Restricted B p
  /-- Selected stationary law on the same alphabet. -/
  part : Restricted B q
  /-- One domination constant works for cylinders of every length. -/
  dom (u : List ℕ) : q u ≤ C * p u

namespace Component
variable {B : ℕ} {p q : Law} {C : ℝ} (h : Component B p q C)

/-- Likelihood ratio on a prefix, with value zero on a null prefix by Lean division. -/
def density (p q : Law) (u : List ℕ) := q u / p u

/-- Second moment of the prefix likelihood ratio under the base law. -/
def score (B : ℕ) (p q : Law) (n : ℕ) :=
  ∑ u ∈ alphabet B n, p u * density p q u ^ 2

include h

/-- Domination makes reweighting exact even on prefixes of zero base mass. -/
theorem times (u : List ℕ) : p u * density p q u = q u := by
  rcases (h.base.law.2.1 u).1.eq_or_lt with z | a
  · rw [← z, zero_mul]
    exact le_antisymm (h.part.law.2.1 u).1 (by simpa [← z] using h.dom u)
  exact mul_div_cancel₀ _ a.ne'

/-- Likelihood ratios can serve as nonnegative selection weights. -/
theorem positive (u : List ℕ) : 0 ≤ density p q u :=
  div_nonneg (h.part.law.2.1 u).1 (h.base.law.2.1 u).1

/-- The common domination constant bounds every finite second moment. -/
theorem bounded (n : ℕ) : score B p q n ≤ C := by
  rw [← mul_one C, ← h.part.total n, mul_sum]
  apply sum_le_sum
  intro u _
  have a := mul_le_mul_of_nonneg_right (h.dom u) (h.positive u)
  rw [← h.times u] at a ⊢
  linarith

/-- All cross terms collapse by consistency on the prefix tree. -/
theorem increment (n k : ℕ) :
    score B p q (n + k) - score B p q n =
      ∑ u ∈ alphabet B n, ∑ v ∈ alphabet B k,
        p (u ++ v) * (density p q (u ++ v) - density p q u) ^ 2 := by
  unfold score
  rw [alphabet_append, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  have eq (v : List ℕ) :
      p (u ++ v) * (density p q (u ++ v) - density p q u) ^ 2 =
        p (u ++ v) * density p q (u ++ v) ^ 2 -
        q (u ++ v) * (2 * density p q u) + p (u ++ v) * density p q u ^ 2 := by
    rw [← h.times (u ++ v)]
    ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, h.base.after, h.part.after,
      ← h.times u]
  ring

/-- Increasing bounded second moments converge to a ceiling for all prefix scores. -/
theorem limit : ∃ a : ℝ, Tendsto (score B p q) atTop (𝓝 a) ∧ ∀ n, score B p q n ≤ a := by
  have b : BddAbove (Set.range (score B p q)) := ⟨C, by rintro _ ⟨n, rfl⟩; exact h.bounded n⟩
  have m : Monotone (score B p q) := by
    intro n k le
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [← sub_nonneg, h.increment]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (h.base.law.2.1 _).1 (sq_nonneg _)
  exact ⟨_, tendsto_atTop_ciSup m b, le_ciSup b⟩

/-- Approximation in sum norm, with no restriction on the extra length. -/
theorem approximate {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (∑ u ∈ alphabet B n, ∑ v ∈ alphabet B k,
      |p (u ++ v) * density p q u - q (u ++ v)|) < ε := by
  obtain ⟨a, t, b⟩ := h.limit
  filter_upwards [t.eventually (lt_mem_nhds (show a - ε ^ 2 < a by nlinarith))] with n hn k
  have one : ∑ u ∈ alphabet B n, ∑ v ∈ alphabet B k, p (u ++ v) = 1 := by
    rw [← alphabet_append B n k p, h.base.total]
  -- Convert the quadratic estimate to an absolute error before summing over prefixes.
  have low : 2 * ε * (∑ u ∈ alphabet B n, ∑ v ∈ alphabet B k,
      |p (u ++ v) * density p q u - q (u ++ v)|) ≤
      score B p q (n + k) - score B p q n + ε ^ 2 := by
    rw [h.increment, ← mul_one (ε ^ 2), ← one]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    rw [← h.times (u ++ v), ← mul_sub, abs_mul, abs_of_nonneg (h.base.law.2.1 _).1]
    have z := mul_nonneg (h.base.law.2.1 (u ++ v)).1
      (sq_nonneg (|density p q u - density p q (u ++ v)| - ε))
    rw [sub_sq, sq_abs] at z
    linarith
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2 * ε)
  linarith [b (n + k)]

/-- Test a cylinder starting any number of steps after selection.
Summing only over extensions ending in w never increases the error. -/
theorem later {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i w,
      |(∑ u ∈ alphabet B n, density p q u *
        ∑ v ∈ alphabet B i, p (u ++ v ++ w)) - q w| < ε := by
  filter_upwards [h.approximate he] with n hn i w
  by_cases hw : w ∈ alphabet B w.length
  · have eq : ∑ u ∈ alphabet B n, ∑ v ∈ alphabet B i, q (u ++ v ++ w) = q w := by
      rw [← alphabet_append B n i (fun v => q (v ++ w)), h.part.before]
    rw [← eq, ← sum_sub_distrib]
    refine lt_of_le_of_lt (abs_sum_le_sum_abs ..) (lt_of_le_of_lt ?_ (hn (i + w.length)))
    apply sum_le_sum
    intro u _
    rw [mul_sum, ← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs ..) ?_
    have sub : (alphabet B i).image (fun v => v ++ w) ⊆ alphabet B (i + w.length) := by
      intro v hv
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
      simp only [mem_alphabet, List.length_append, List.mem_append] at hw hr ⊢
      exact ⟨by omega, fun j hj => hj.elim (hr.2 j) (hw.2 j)⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _))
    rw [sum_image (by intro a _ b _ eq; exact List.append_cancel_right eq)]
    simp only [List.append_assoc, mul_comm]
    exact le_rfl
  simp only [mem_alphabet, true_and, not_forall, not_lt] at hw
  obtain ⟨j, hj, b⟩ := hw
  have e (u v : List ℕ) : p (u ++ v ++ w) = 0 := h.base.cut _ j (by simp [hj]) b
  simpa [← List.append_assoc, e, h.part.cut w j hj b] using he

end Component
end StationaryWords
