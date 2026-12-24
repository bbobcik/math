module

public import Collatz.TreeExtremes
public import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Conjecture C for signed integer roots

A statement check for Applegate and Lagarias, On the Distribution of
3x+1 Trees, section 2, equations (5)–(7). Define the leaves using only
forward iteration on integers. No residue table enters the definitions.
Read the two limits at the end, then the equalities that justify them.
-/

@[expose] public section
noncomputable section
namespace Collatz.TreeStatement
open Filter Topology InverseTree

/-- An odd step includes exactly one halving. Both branches divide exactly. -/
def T (x : ℤ) := if 2 ∣ x then x / 2 else (3 * x + 1) / 2

/-- Keep the starting label, every intermediate label and the root prime
to three. A return to a previous label at a different depth is allowed. -/
def level (k : ℕ) (a : ℤ) : Set ℤ :=
  {x | T^[k] x = a ∧ ∀ i ≤ k, ¬ 3 ∣ T^[i] x}

/-- N*_k(a), the leaf count of the pruned tree. -/
def Nstar (k : ℕ) (a : ℤ) := (level k a).ncard

/-- w_j^k(a) via the gap representation. Each gap ends in one edge of
weight one. The remaining steps are forced doublings of weight zero. -/
def weightCount (k j : ℕ) (a : ℤ) := gaps k j (a % 3 ^ (k + 1)).toNat

/-- All sizes attained at this depth. The root can change with k. -/
def sizes (k : ℕ) : Set ℕ := {Nstar k a | (a : ℤ) (_ : ¬ 3 ∣ a)}

/-- Once the initial label is a unit the forward orbit stays in the units.
Conversely the pruning test includes time zero. -/
theorem level_eq (k : ℕ) {a : ℤ} (ha : ¬ 3 ∣ a) :
    level k a = (Signed.inputs k a : Set ℤ) := by
  have step : T = Signed.tick := by
    funext x
    simp only [T, Signed.tick, Int.dvd_iff_emod_eq_zero]
  ext x
  rw [level, Set.mem_ofPred_eq, step, Finset.mem_coe,
    Signed.mem_inputs (mt Int.dvd_iff_emod_eq_zero.mpr ha)]
  simp only [Int.dvd_iff_emod_eq_zero]
  exact ⟨fun h => ⟨h.2 0 (Nat.zero_le k), h.1⟩,
    fun h => ⟨h.2, fun i _ => Signed.unit_iterate i x h.1⟩⟩

/-- Set.ncard assigns zero to infinite sets, so verify finiteness explicitly. -/
theorem finite_level (k : ℕ) {a : ℤ} (ha : ¬ 3 ∣ a) : (level k a).Finite := by
  rw [level_eq k ha]
  exact Finset.finite_toSet _

/-- Partition the signed leaf count by weight using a single residue
representative for all weights at this depth. -/
theorem by_weight (k : ℕ) {a : ℤ} (ha : ¬ 3 ∣ a) :
    Nstar k a = ∑ j ∈ Finset.range (k + 1), weightCount k j a := by
  -- Reduce in the integers first. Casting a negative root directly would send it to zero.
  have e : a ≡ ((a % 3 ^ (k + 1)).toNat : ℤ) [ZMOD 3 ^ (k + 1)] := by
    unfold Int.ModEq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_emod]
  rw [Nstar, level_eq k ha, Set.ncard_coe_finset,
    Signed.card (mt Int.dvd_iff_emod_eq_zero.mpr ha) e, depth]
  rfl

/-- Both inclusions matter. Each table entry has a witness and every
signed root has its count represented in the table. -/
theorem sizes_eq (k : ℕ) : sizes k = (counts k : Set ℕ) := by
  ext b
  unfold sizes Nstar
  rw [Finset.mem_coe, signed_counts]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, mt Int.dvd_iff_emod_eq_zero.mpr ha, by rw [level_eq k ha, Set.ncard_coe_finset]⟩
  rintro ⟨a, ha, rfl⟩
  have u := mt Int.dvd_iff_emod_eq_zero.mp ha
  exact ⟨a, u, by rw [level_eq k u, Set.ncard_coe_finset]⟩

/-- The infimum and supremum are attained in a finite nonempty set. -/
theorem limits :
    Tendsto (fun k : ℕ => ((sInf (sizes k) : ℕ) : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (4 / 3 : ℝ)) ∧
    Tendsto (fun k : ℕ => ((sSup (sizes k) : ℕ) : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (4 / 3 : ℝ)) := by
  simp_rw [sizes_eq, fun k => (counts_nonempty k).csInf_eq_min',
    fun k => (counts_nonempty k).csSup_eq_max']
  exact conjectureC_limits

/-- This includes the constant choice a k = 1 and adversarial choices
depending on depth. The term at k = 0 does not affect the limit. -/
theorem moving (a : ℕ → ℤ) (ha : ∀ k, ¬ 3 ∣ a k) :
    Tendsto (fun k : ℕ => ((level k (a k)).ncard : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (4 / 3 : ℝ)) := by
  apply nth_root_limit (fun k => (level k (a k)).ncard)
  intro k
  rw [← Finset.mem_coe, ← sizes_eq]
  exact ⟨a k, ha k, rfl⟩

end Collatz.TreeStatement
