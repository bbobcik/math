module

public import Collatz.SignedInputs

/-!
# Extremal growth rates of pruned trees

The two limits in Applegate and Lagarias, section 2, page 7.
The extrema range over exactly the leaf counts attained by all integer
roots prime to three. Each depth has its own witnesses.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset Filter Topology Real

/-- All attainable counts can be enumerated using k+1 trits. -/
def counts (k : ℕ) :=
  ((range (3 ^ (k + 1))).filter fun y => y % 3 ≠ 0).image (leaves k)

/-- The finite residue table realizes exactly the leaf counts possible at natural unit
roots. -/
theorem mem_counts (k b : ℕ) : b ∈ counts k ↔ ∃ z : Root, leaves k z.val = b := by
  constructor
  · intro h
    obtain ⟨y, d, e⟩ := mem_image.mp h
    exact ⟨⟨y, (mem_filter.mp d).2⟩, e⟩
  rintro ⟨z, rfl⟩
  apply (finite_test k (fun n => n ∈ counts k)).mpr _ z.val z.property
  exact fun y hy hz => mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_range.mpr hy, hz⟩, rfl⟩

/-- The same table captures all signed unit roots, including negative targets. -/
theorem signed_counts (k b : ℕ) :
    b ∈ counts k ↔ ∃ x : ℤ, x % 3 ≠ 0 ∧ (Signed.inputs k x).card = b := by
  rw [mem_counts]
  constructor
  · rintro ⟨z, rfl⟩
    have unit : (z.val : ℤ) % 3 ≠ 0 := by have := z.property; omega
    exact ⟨_, unit, Signed.card unit (Int.ModEq.refl _)⟩
  rintro ⟨x, h, rfl⟩
  obtain ⟨z, e⟩ := Signed.representative k x h
  exact ⟨z, e.symm⟩

/-- A unit root supplies a witness so that both finite extrema exist. -/
theorem counts_nonempty (k : ℕ) : (counts k).Nonempty :=
  ⟨_, (mem_counts k _).mpr ⟨⟨1, by decide⟩, rfl⟩⟩

/-- N⁻(k), the smallest number of unit inputs reaching a unit target in exactly k ticks. -/
def Nminus (k : ℕ) := (counts k).min' (counts_nonempty k)

/-- N⁺(k), the largest number of unit inputs reaching a unit target in exactly k ticks. -/
def Nplus (k : ℕ) := (counts k).max' (counts_nonempty k)

/-- Uniformity permits any choice of root at each new depth. -/
theorem nth_root_limit (b : ℕ → ℕ) (h : ∀ k, b k ∈ counts k) :
    Tendsto (fun k : ℕ => (b k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (4 / 3 : ℝ)) := by
  -- Choose a witness separately at each depth. Uniformity supplies one threshold for all of them.
  choose z eq using fun k => (mem_counts k _).mp (h k)
  have lim : Tendsto (fun k : ℕ => log (b k) / k) atTop (𝓝 (log (4 / 3))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [conjectureC _ (half_pos he)] with k a
    rw [Real.dist_eq, ← eq k]
    exact (a (z k)).trans_lt (half_lt_self he)
  -- Positivity justifies converting the logarithmic limit back to real powers.
  have t := continuous_exp.continuousAt.tendsto.comp lim
  rw [exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at t
  apply t.congr
  intro k
  have pos : 0 < b k := (positive k (z k).val).trans_eq (eq k)
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr pos), Function.comp_apply, div_eq_mul_inv]

/-- Conjecture C in the original minimum and maximum formulation. -/
theorem conjectureC_limits :
    Tendsto (fun k : ℕ => (Nminus k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (4 / 3 : ℝ)) ∧
    Tendsto (fun k : ℕ => (Nplus k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (4 / 3 : ℝ)) :=
  ⟨nth_root_limit Nminus (fun _ => min'_mem _ _),
   nth_root_limit Nplus (fun _ => max'_mem _ _)⟩

/-- The same result in integer arithmetic on actual forward preimage sets. -/
theorem conjectureC_integer :
    Growth.IntegerRate (fun k (z : Root) => (inputs k z.val).card) 4 3 :=
  integer_iff.mpr conjectureC

end Collatz.InverseTree
