module

public import Collatz.QuotientLaws
public import Collatz.UnitOrbit

/-! Halving on compatible ternary units. Each finite modulus is odd,
so division by two has one compatible residue at every precision. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory StationaryWords
open scoped Classical ENNReal

/-- The canonical half modulo an odd power of three. -/
def halfResid (n z : ℕ) := if z%2 = 0 then z/2 else (z+3^n)/2

/-- Adding the odd modulus reverses parity. -/
private theorem pow_odd (n : ℕ) : 3^n%2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Doubling this residue recovers its input modulo the chosen precision. -/
theorem halfResid_spec (n z : ℕ) (hz : z < 3^n) :
    halfResid n z < 3^n ∧ 2*halfResid n z ≡ z [MOD 3^n] := by
  have p := pow_odd n
  have pp : 0 < 3^n := by positivity
  unfold halfResid
  split <;> rename_i h
  · have e : 2*(z/2) = z := by omega
    constructor
    · omega
    · rw [e]
  · have e : 2*((z+3^n)/2) = z+3^n := by omega
    constructor
    · omega
    · rw [e]; unfold Nat.ModEq; simp

/-- Halving all finite representatives gives a compatible ternary unit. -/
def halfUnit (x : TernaryUnit) : TernaryUnit where
  val n := halfResid n (x.val n)
  lt n := (halfResid_spec n _ (x.lt n)).1
  unit n := by
    have e := (halfResid_spec (n+1) _ (x.lt (n+1))).2.of_dvd (dvd_pow_self 3 (by omega))
    have u := x.unit n
    unfold Nat.ModEq at e
    intro h
    rw [Nat.mul_mod,h] at e
    simp at e
    exact u e.symm
  next n := by
    have a := (halfResid_spec (n+1) _ (x.lt (n+1))).2.of_dvd (pow_dvd_pow 3 (Nat.le_succ n))
    have b := (halfResid_spec n _ (x.lt n)).2
    have c : x.val (n+1) ≡ x.val n [MOD 3^n] := by unfold Nat.ModEq; rw [x.next, Nat.mod_eq_of_lt (x.lt n)]
    have eq := Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow_left n (by decide : Nat.Coprime 3 2)) (a.trans (c.trans b.symm))
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (halfResid_spec n _ (x.lt n)).1] using eq

/-- The preimage of a finite cylinder is the cylinder of its double. -/
theorem half_preimage {n z : ℕ} (hz : z < 3^n) :
    halfUnit ⁻¹' cell n z = cell n ((2*z)%3^n) := by
  ext x
  simp only [Set.mem_preimage,cell,Set.mem_ofPred_eq]
  have e := (halfResid_spec n (x.val n) (x.lt n)).2
  change halfResid n (x.val n) = z ↔ x.val n = 2*z%3^n
  constructor
  · intro h
    rw [h] at e
    unfold Nat.ModEq at e
    simpa [Nat.mod_eq_of_lt (x.lt n)] using e.symm
  · intro h
    have v : 2*halfResid n (x.val n) ≡ 2*z [MOD 3^n] := by
      apply e.trans
      unfold Nat.ModEq
      rw [h,Nat.mod_mod]
    have eq := Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow_left n (by decide : Nat.Coprime 3 2)) v
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (halfResid_spec n _ (x.lt n)).1,Nat.mod_eq_of_lt hz] using eq

/-- Cylinder preimages are measurable, hence so is halving. -/
theorem half_measurable : Measurable halfUnit := by
  apply measurable_generateFrom (s := cylinderAlgebra)
  intro s hs
  obtain ⟨n,t,_,valid,rfl⟩ := assemble_cells hs
  simp only [Set.preimage_iUnion]
  exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun h => by
    rw [half_preimage (valid z h).1]
    exact cell_measurable _ _

/-- Doubling permutes the unit cylinders, so uniform probability is preserved. -/
theorem half_preserves : Measure.map halfUnit uniformUnits = uniformUnits := by
  have : IsFiniteMeasure (Measure.map halfUnit uniformUnits) := Measure.isFiniteMeasure_map uniformUnits halfUnit
  apply le_antisymm <;> apply (measure_le_cells _ _).mpr <;> intro n hn z hz hu
  all_goals
    have hp : (2*z)%3^n < 3^n := Nat.mod_lt _ (by positivity)
    have hunit : ((2*z)%3^n)%3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
      omega
    rw [Measure.map_apply half_measurable (cell_measurable n z),half_preimage hz,
      uniform_cell hn hp hunit,uniform_cell hn hz hu]

/-- The even branch accounts for three quarters of the quarter-law
mass at a cell, giving a uniform domination of its halving image. -/
theorem half_le : Measure.map halfUnit quarterMeasure ≤
    ENNReal.ofReal (4/3:ℝ) • quarterMeasure := by
  have : IsFiniteMeasure (Measure.map halfUnit quarterMeasure) := Measure.isFiniteMeasure_map quarterMeasure halfUnit
  have : IsFiniteMeasure (ENNReal.ofReal (4/3:ℝ) • quarterMeasure) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply (measure_le_cells _ _).mpr
  intro n hn z hz hu
  have hp : (2*z)%3^n < 3^n := Nat.mod_lt _ (by positivity)
  have he : cylinderMass n ((2*z)%3^n) = cylinderMass n (2*z) :=
    mass_digits Quarter.law n (by simp [Nat.ModEq])
  have cmp : cylinderMass n (2*z) ≤ (4/3:ℝ)*cylinderMass n z := by
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    have e := density_step i z
    have hnon : 0 ≤ oddPull (residueDensity i) z := by
      unfold oddPull
      split
      · unfold residueDensity
        exact mul_nonneg (by positivity) (residue_bounds (stationary Quarter.member) _ _).1
      · exact le_rfl
    unfold residueDensity at e hnon
    have pos : 0 < (2/3:ℝ)*3^(i+1) := by positivity
    nlinarith
  rw [Measure.map_apply half_measurable (cell_measurable n z),half_preimage hz,
    quarter_cell hp,smul_apply,smul_eq_mul,quarter_cell hz,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [he]
  exact cmp

end Collatz.InverseTree
