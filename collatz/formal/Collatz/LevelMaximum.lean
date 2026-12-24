module

public import Collatz.LevelDensity

/-! A first-crossing partition for finite-level densities. A level can
exceed a threshold only in one first-crossing cylinder. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree.TernaryMass
open MeasureTheory MeasurableSpace Finset Filter
open scoped Classical ENNReal
variable (W : TernaryMass)

/-- The first crossing at precision n+1, specified by its representative.
Earlier trits are recovered by reduction modulo powers of three. -/
def crosses (M : ℕ) (n z : ℕ) : Prop :=
  (M:ℝ) < W.mass (n+1) z * unitScale (n+1) ∧
  ∀ i : ℕ, 1 ≤ i → i < n+1 → W.mass i (z%3^i)*unitScale i ≤ M

/-- Every first-crossing event uses only finitely many trits. -/
def crossing (M n : ℕ) : Set TernaryUnit := {x | W.crosses M n (x.val (n+1))}

/-- First-crossing events are measurable at their own precision. -/
theorem crossing_measurable (M n : ℕ) : MeasurableSet (W.crossing M n) := by
  exact measurableSet_generateFrom (s := cylinderAlgebra)
    ⟨n+1,by omega,W.crosses M n,rfl⟩

/-- A point can first cross at only one precision. -/
theorem crossing_disjoint (M : ℕ) : Pairwise (Function.onFun Disjoint (W.crossing M)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have a := hi.1
  have b := hj.1
  rcases lt_or_gt_of_ne hij with lt|gt
  · have c := hj.2 (i+1) (by omega) (by omega)
    rw [x.project (by omega : i+1 ≤ j+1)] at c
    exact (not_lt_of_ge c) a
  · have c := hi.2 (j+1) (by omega) (by omega)
    rw [x.project (by omega : j+1 ≤ i+1)] at c
    exact (not_lt_of_ge c) b

/-- On a first-crossing event the stationary probability pays at
least M times its uniform probability. -/
theorem crossing_bound (M n : ℕ) :
    (M:ℝ≥0∞) * uniformUnits (W.crossing M n) ≤ W.probability (W.crossing M n) := by
  let E := W.crossing M n
  let g (z : ℕ) : ℝ := if W.crosses M n z then 1 else 0
  have meas : MeasurableSet E := W.crossing_measurable M n
  have eq (x : TernaryUnit) : g (x.val (n+1)) = E.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : W.crosses M n (x.val (n+1)) <;> simp [g,E,crossing,Set.indicator,h]
  have prod (x : TernaryUnit) : W.level (n+1) x * E.indicator (fun _ => (1:ℝ)) x =
      E.indicator (W.level (n+1)) x := by
    by_cases h : x ∈ E <;> simp [h]
  have test := W.test_level (n := n+1) (by omega) g
  simp_rw [eq,prod] at test
  rw [integral_indicator_const _ meas,smul_eq_mul,mul_one] at test
  have comp : (∫ x, E.indicator (fun _ => (M:ℝ)) x ∂uniformUnits) ≤
      ∫ x, E.indicator (W.level (n+1)) x ∂uniformUnits := by
    apply integral_mono_ae ((integrable_const (M:ℝ)).indicator meas)
      ((W.integrable (n+1)).indicator meas)
    filter_upwards [] with x
    by_cases h : x ∈ E
    · have h' := (show W.crosses M n (x.val (n+1)) from h).1
      simpa [h,level] using h'.le
    · simp [h]
  rw [integral_indicator_const _ meas,smul_eq_mul,test] at comp
  have bound := ENNReal.ofReal_le_ofReal comp
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at bound
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at bound
  simpa [E,mul_comm] using bound

/-- The probability of crossing at any level is at most 1/M.
The first-crossing events are disjoint under both probability laws. -/
theorem crossing_all_bound (M : ℕ) :
    (M:ℝ≥0∞) * uniformUnits (⋃ n, W.crossing M n) ≤ 1 := by
  rw [measure_iUnion (W.crossing_disjoint M) (W.crossing_measurable M),
    ← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' n, W.probability (W.crossing M n) := tsum_le_tsum (W.crossing_bound M)
    _ = W.probability (⋃ n, W.crossing M n) :=
      (measure_iUnion (W.crossing_disjoint M) (W.crossing_measurable M)).symm
    _ ≤ 1 := by simpa using measure_mono (μ := W.probability) (Set.subset_univ (⋃ n, W.crossing M n))

/-- Almost every unit has a finite bound on all positive-precision
levels. First crossings cost disjoint stationary probability, so the
chance of crossing M is at most 1/M and tends to zero. -/
theorem level_bounded : ∀ᵐ x ∂uniformUnits, ∃ M : ℕ, 1 ≤ M ∧
    ∀ i : ℕ, 1 ≤ i → W.level i x ≤ (M:ℝ) := by
  let bad : Set TernaryUnit := {x | ¬ ∃ M : ℕ, 1 ≤ M ∧
    ∀ i : ℕ, 1 ≤ i → W.level i x ≤ (M:ℝ)}
  have sub (M : ℕ) : bad ⊆ ⋃ n, W.crossing M n := by
    intro x hx
    have ex : ∃ n : ℕ, (M:ℝ) < W.level (n+1) x := by
      by_contra h
      have hM : ∀ i : ℕ, 1 ≤ i → W.level i x ≤ ((M+1:ℕ):ℝ) := by
        intro i hi
        obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
        have le : W.level (j+1) x ≤ M := le_of_not_gt (fun e => h ⟨j,e⟩)
        exact le.trans (by exact_mod_cast Nat.le_succ M)
      exact hx ⟨M+1,by omega,hM⟩
    let n := Nat.find ex
    have first : (M:ℝ) < W.level (n+1) x := Nat.find_spec ex
    have prior (j : ℕ) (hj : j < n) : W.level (j+1) x ≤ M :=
      le_of_not_gt (Nat.find_min ex hj)
    refine Set.mem_iUnion.mpr ⟨n,?_,?_⟩
    · exact first
    · intro i hi hi2
      obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
      rw [x.project (by omega : j+1 ≤ n+1)]
      exact prior j (by omega)
  have zero : uniformUnits bad = 0 := by
    apply le_antisymm _ bot_le
    refine ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero ?_
    filter_upwards [] with M
    apply ENNReal.le_inv_iff_mul_le.mpr
    calc
      uniformUnits bad * M ≤ uniformUnits (⋃ n, W.crossing M n) * M :=
        mul_le_mul_left (measure_mono (sub M)) _
      _ ≤ 1 := by simpa [mul_comm] using W.crossing_all_bound M
  exact (measure_eq_zero_iff_ae_notMem.mp zero).mono (by intro x hx; exact not_not.mp hx)

end Collatz.InverseTree.TernaryMass
