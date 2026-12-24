module

public import Collatz.DensityEquivalence
public import Collatz.TreeExtremes

/-! Transfer the two-sided bounds to signed integer roots and to
compatible ternary roots. Taking extrema at each depth gives precisely
the multiplicative version of the original two limits. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset

/-- The normalized count at a compatible ternary root. The final unit
test requires one more trit than the maximum number of odd ticks. -/
def treeProfile (k : ℕ) (x : TernaryUnit) : ℝ := normalized k (x.val (k+1))

/-- The embedding of integer units preserves the count at every depth. -/
theorem treeProfile_nat (k z : ℕ) (hz : z%3 ≠ 0) :
    treeProfile k (.ofNat z hz) = normalized k z := by
  unfold treeProfile normalized
  rw [leaves_congr (x := (TernaryUnit.ofNat z hz).val (k+1)) (y := z)
    (by simp [Nat.ModEq,TernaryUnit.ofNat])]

/-- Passing from ordinary natural roots to all compatible ternary
roots leaves the admissible constants unchanged. -/
theorem between_towers (a b : ℝ) (k : ℕ) :
    BetweenUnits a b (normalized k) ↔
      ∀ x : TernaryUnit, a ≤ treeProfile k x ∧ treeProfile k x ≤ b := by
  constructor
  · exact fun h x => h _ (x.unit k)
  intro h z hz
  simpa only [treeProfile_nat] using h (.ofNat z hz)

/-- Finite residue classes enumerate every possible signed count. -/
theorem between_signed (a b : ℝ) (k : ℕ) :
    BetweenUnits a b (normalized k) ↔
      ∀ x : ℤ, x%3 ≠ 0 → a ≤ (3/4:ℝ)^k * (Signed.inputs k x).card ∧
        (3/4:ℝ)^k * (Signed.inputs k x).card ≤ b := by
  constructor
  · intro h x hx
    obtain ⟨z,e⟩ := Signed.representative k x hx
    rw [e]
    exact h _ z.property
  intro h z hz
  obtain ⟨x,hx,e⟩ := (signed_counts k _).mp ((mem_counts k _).mpr ⟨⟨z,hz⟩,rfl⟩)
  unfold normalized
  rw [← e]
  exact h _ hx

/-- The two endpoints may be attained at unrelated roots. -/
theorem between_extremes (a b : ℝ) (k : ℕ) :
    BetweenUnits a b (normalized k) ↔
      a ≤ (3/4:ℝ)^k * Nminus k ∧ (3/4:ℝ)^k * Nplus k ≤ b := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (mem_counts k (Nminus k)).mp (min'_mem _ _)
    obtain ⟨y,hy⟩ := (mem_counts k (Nplus k)).mp (max'_mem _ _)
    rw [← hx,← hy]
    exact ⟨(h _ x.property).1,(h _ y.property).2⟩
  rintro ⟨lo,hi⟩ z hz
  have mem := (mem_counts k (leaves k z)).mpr ⟨⟨z,hz⟩,rfl⟩
  exact ⟨lo.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min'_le _ _ mem))
    (by positivity)),(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max' _ _ mem))
    (by positivity)).trans hi⟩

/-- Conjecture C′ in terms of minima and maxima of the original
pruned tree counts is equivalent to bounded positive density. -/
theorem extremes_iff_density :
    (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ k : ℕ,
      a ≤ (3/4:ℝ)^k * Nminus k ∧ (3/4:ℝ)^k * Nplus k ≤ b) ↔ BoundedDensity := by
  simp_rw [← between_extremes]
  exact sharp_equivalences.2.2

end Collatz.InverseTree
