module

public import Triples.GridEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The inequality on an observed edge (Appendix A)

The potential is stored with its sign reversed. On a closed path it
telescopes to zero. On an open negative path we lose at most the
range of the potential, since the destination potential is nonnegative.
-/

@[expose] public section
namespace Collatz.Triples.Grid

variable {d : Grid} {a b g : ℕ} {data : ℕ → ℕ}

/-- The destination phase satisfies the same congruence as the
tripled source phase after the normalization factor is removed. -/
theorem next_phase (ea : d.admits a = true) (eb : d.admits b = true)
    (bp : 0 < b) (large : 2^(d.depth+1) ≤ a) (step : d.Transition a b g) :
    d.destination (d.phase a (height a)) (d.factor (d.oldIndex a b g)) =
      d.phase b (height b) := by
  let f := d.factor (d.oldIndex a b g)
  obtain ⟨ma,ca⟩ := phase_spec ea (height a)
  obtain ⟨mb,cb⟩ := phase_spec eb (height b)
  have factorEq : f = 2 ∨ f = 4 := by unfold f factor; split <;> simp
  obtain ⟨md,cd⟩ := destination_spec ma factorEq
  have heightEq := (normalize bp large step).1
  have e : (2 : ℤ)^height a*f = 2^g*2^height b := by exact_mod_cast heightEq
  have pow : ∃ n : ℕ, (2 : ℤ)^n = 2^g*2^height b := ⟨g+height b,pow_add _ _ _⟩
  obtain ⟨n,en⟩ := pow
  apply cancel_phase (n := n) _ md mb
  rw [en]
  have raw : 3*(-d.signed a) ≡ 2^g*(-d.signed b) [ZMOD d.q] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1,by unfold Transition at step; linarith⟩
  calc
    _ = (2 : ℤ)^height a*(f*d.destination (d.phase a (height a)) f) := by
      rw [← mul_assoc,e]
    _ ≡ (2 : ℤ)^height a*(3*d.phase a (height a)) [ZMOD d.q] := cd.mul_left _
    _ = 3*((2 : ℤ)^height a*d.phase a (height a)) := by ring
    _ ≡ 3*(-d.signed a) [ZMOD d.q] := ca.mul_left _
    _ ≡ 2^g*(-d.signed b) [ZMOD d.q] := raw
    _ ≡ 2^g*(2^height b*d.phase b (height b)) [ZMOD d.q] := cb.symm.mul_left _
    _ = _ := by ring

/-- The nonnegative number stored at the current vertex. -/
def value (d : Grid) (data : ℕ → ℕ) (a : ℕ) :=
  d.potential data (d.phase a (height a)) (d.index a)

/-- The exhaustive test includes this source. -/
theorem source_checked (cert : d.verified data = true) (ea : d.admits a = true)
    (pos : 0 < a) :
    d.vertex data (d.phase a (height a)) (d.index a-d.half) = true := by
  have all := List.all_eq_true.mp cert _ (phase_spec ea (height a)).1
  have eq : 2^(d.k-1) = d.half := by cases d <;> decide
  obtain ⟨lo,hi⟩ := d.bin_range pos
  have := d.half_eq
  exact Sieve.checked _ _ _ all _ (by omega) (by omega)

/-- Write the exact per-step weight in natural numbers so that
no saturated subtraction can enter the comparison. -/
theorem edge_weight {x K : ℕ} (cert : d.verified data = true)
    (ea : d.admits a = true) (eb : d.admits b = true)
    (odd : a%2 = 1) (bp : 0 < b) (large : 2^(d.depth+1) ≤ a)
    (step : d.Transition a b g) (width : height a ≤ K)
    (matchAt : (d.q : ℤ)*x ≡ d.signed a [ZMOD 2^K]) :
    d.value data a ≤ 250000 ∧
    (d.negative = false → d.value data b + 4 ≤ d.value data a + 3*copies x K) ∧
    (d.negative = true → d.value data b + 4001 ≤ d.value data a + 3000*copies x K) := by
  have pos : 0 < a := by omega
  have check := source_checked cert ea pos
  rw [vertex,Nat.add_sub_of_le (d.bin_range pos).1] at check
  let v := d.phase a (height a)
  let r := d.raw (d.index a)
  let next := d.successor data v
  have actual : next (d.oldIndex a b g) = d.value data b := by
    have same := next_phase ea eb bp large step
    unfold value
    rw [← same,(normalize bp large step).2]
    rfl
  have high : d.value data b ≤ max (max (next r) (next (r+1)))
      (max (next (r+2)) (next (r+3))) := by
    have range : r ≤ d.oldIndex a b g ∧ d.oldIndex a b g < r+4 := raw_bounds large step
    have h : d.oldIndex a b g = r ∨ d.oldIndex a b g = r+1 ∨
        d.oldIndex a b g = r+2 ∨ d.oldIndex a b g = r+3 := by omega
    rw [← actual]
    rcases h with e | e | e | e <;> rw [e] <;> omega
  have count := measured_charge ea odd large width matchAt
  unfold next v r at high
  unfold value at *
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨cap,check⟩ := check
  refine ⟨cap,fun hn => ?_,fun hn => ?_⟩
  · simp only [hn,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at check
    omega
  · simp only [hn,↓reduceIte,decide_eq_true_eq] at check
    omega

end Collatz.Triples.Grid
