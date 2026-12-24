module

public import Collatz.HalfUnit
public import Collatz.QuarterRates

/-! Division by two preserves the uniform law and acts transitively
on the unit residues of every finite quotient. Therefore an invariant
finite measure is determined by its total mass, and an invariant set
has probability zero or one. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Finset Filter
open scoped ENNReal

/-- All canonical unit cells at one level partition the space. -/
theorem sum_unit_cells (μ : Measure TernaryUnit) {n : ℕ} (hn : 1 ≤ n) :
    ∑ z ∈ unitTable n, μ (cell n z) = μ Set.univ := by
  rw [← measure_biUnion_finset (cell_disjoint n _) (fun z _ => cell_measurable n z)]
  congr 1
  apply Set.eq_univ_of_forall
  intro x
  have hu : x.val n % 3 ≠ 0 := by
    cases n with
    | zero => omega
    | succ i => exact x.unit i
  exact Set.mem_iUnion.mpr ⟨x.val n,Set.mem_iUnion.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (x.lt n),hu⟩,rfl⟩⟩

/-- Invariance under halving gives identical masses on any two
unit cells at the same precision. The orbit length can depend on n. -/
theorem half_equal (μ : Measure TernaryUnit) (inv : Measure.map halfUnit μ = μ)
    {n : ℕ} (hn : 1 ≤ n) {z y : ℕ} (hz : z < 3^n) (hy : y < 3^n)
    (uz : z%3 ≠ 0) (uy : y%3 ≠ 0) : μ (cell n z) = μ (cell n y) := by
  have same (a) (ha : a < 3^n) : μ (cell n a) = μ (cell n ((2*a)%3^n)) := by
    have e := Measure.map_apply (μ := μ) half_measurable (cell_measurable n a)
    rwa [inv,half_preimage ha] at e
  have iterate (j : ℕ) : μ (cell n z) = μ (cell n ((2^j*z)%3^n)) := by
    induction j with
    | zero => simp [Nat.mod_eq_of_lt hz]
    | succ j ih =>
      rw [ih,same _ (Nat.mod_lt _ (by positivity)),Nat.mul_mod_mod,pow_succ',mul_assoc]
  obtain ⟨l,rfl⟩ : ∃ l, n = l+1 := ⟨n-1,by omega⟩
  obtain ⟨j,_,e⟩ := reach_unit l z y uz uy
  have a : (2^j*z)%3^(l+1) = y := Eq.trans e (Nat.mod_eq_of_lt hy)
  exact (iterate j).trans (by rw [a])

/-- An invariant finite measure is a scalar multiple of the reference
law. This comparison need not assume any density in advance. -/
theorem half_unique (μ : Measure TernaryUnit) [IsFiniteMeasure μ]
    (inv : Measure.map halfUnit μ = μ) : μ = μ Set.univ • uniformUnits := by
  have : IsFiniteMeasure (μ Set.univ • uniformUnits) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  have id (n : ℕ) (hn : 1 ≤ n) (z : ℕ) (hz : z < 3^n) (hu : z%3 ≠ 0) :
      μ (cell n z) = (μ Set.univ • uniformUnits : Measure TernaryUnit) (cell n z) := by
    let ν := (μ Set.univ • uniformUnits : Measure TernaryUnit)
    have hc : ((unitTable n).card : ℝ≥0∞) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (card_pos.mpr
        ⟨z,mem_filter.mpr ⟨mem_range.mpr hz,hu⟩⟩).ne'
    apply (ENNReal.mul_right_inj hc (by finiteness)).mp
    rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const]
    calc
      _ = ∑ y ∈ unitTable n, μ (cell n y) := by
        apply sum_congr rfl
        intro y h
        exact half_equal μ inv hn hz (mem_range.mp (mem_filter.mp h).1) hu (mem_filter.mp h).2
      _ = ∑ y ∈ unitTable n, ν (cell n y) := by
        rw [sum_unit_cells μ hn,sum_unit_cells ν hn]
        simp [ν]
      _ = _ := by
        apply sum_congr rfl
        intro y h
        unfold ν
        rw [smul_apply,smul_apply,uniform_cell hn hz hu,
          uniform_cell hn (mem_range.mp (mem_filter.mp h).1) (mem_filter.mp h).2]
  apply le_antisymm <;> apply (measure_le_cells _ _).mpr <;>
    intro n hn z hz hu <;> rw [id n hn z hz hu]

/-- An almost-invariant set has uniform probability zero or one.
A one-sided inclusion suffices because the measures agree. -/
theorem half_zero_one {s : Set TernaryUnit} (hs : MeasurableSet s)
    (h : halfUnit ⁻¹' s ≤ᵐ[uniformUnits] s) :
    uniformUnits s = 0 ∨ uniformUnits s = 1 := by
  have preserve (t) (ht : MeasurableSet t) : uniformUnits (halfUnit ⁻¹' t) = uniformUnits t := by
    rw [← Measure.map_apply half_measurable ht,half_preserves]
  have e := ae_eq_of_ae_subset_of_measure_ge h (preserve s hs).ge
    (hs.preimage half_measurable).nullMeasurableSet (measure_ne_top _ _)
  have inv : Measure.map halfUnit (uniformUnits.restrict s) = uniformUnits.restrict s := by
    ext t ht
    rw [Measure.map_apply half_measurable ht,
      ← Measure.restrict_congr_set e,Measure.restrict_apply (ht.preimage half_measurable),
      ← Set.preimage_inter,preserve _ (ht.inter hs),Measure.restrict_congr_set e,
      Measure.restrict_apply ht]
  have eq := half_unique _ inv
  have a := congrArg (fun μ : Measure TernaryUnit => μ s) eq
  simp only [Measure.restrict_apply hs,Set.inter_self,Measure.restrict_apply_univ,smul_apply,
    smul_eq_mul] at a
  by_cases z : uniformUnits s = 0
  · exact Or.inl z
  exact Or.inr ((ENNReal.mul_right_inj z (measure_ne_top _ _)).mp (a.symm.trans (mul_one _).symm))

end Collatz.InverseTree
