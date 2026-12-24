module

public import Collatz.HeadDigit
public import Collatz.DensityStatement
public import Collatz.PeriodicTransfer
public import Collatz.UniformLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The one-tick transfer on a finite ternary quotient follows by
splitting the first geometric gap at zero. A completed gap consumes
one trit. The unfinished gap retains its original geometric law. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords ObservedEntropy

/-- Evaluate any stationary gap law on the representative z. -/
def residueMass (x : Law) (n z : ℕ) := digitLaw x n (z : ZMod (3^n))

/-- The probability restricted to one specified first gap index. -/
def firstMass (x : Law) (n z g : ℕ) :=
  ∑' u : Word n, if digits (n+1) (g,u) = (z : ZMod (3^(n+1))) then
    x (g :: Word.list n u) else 0

/-- Regroup the countable sum by the first gap, using its absolute
summability as a subfamily of a probability distribution. -/
theorem firstMass_sum {x : Law} (hx : Stationary x) (n z : ℕ) :
    HasSum (firstMass x n z) (residueMass x (n+1) z) := by
  let f (v : ℕ × Word n) := if digits (n+1) v = (z : ZMod (3^(n+1))) then
    x (v.1 :: Word.list n v.2) else 0
  have h : HasSum f (residueMass x (n+1) z) :=
    fiber (digits (n+1)) (Word.total hx (n+1)).summable _
  exact h.prod_fiberwise (fun i => (h.summable.prod_factor i).hasSum)

/-- A single formula covers the quarter and fair laws and tilted
geometric laws. No limiting approximation replaces the pruning test. -/
theorem residue_step {x : Law} (hx : Stationary x) (p : ℝ)
    (geom : ∀ i u, x (i::u) = p*(1-p)^i*x u) (n z : ℕ) :
    residueMass x (n+1) z = (1-p)*residueMass x (n+1) (2*z) +
      p*oddPull (residueMass x n) z := by
  have first : firstMass x n z 0 = p * oddPull (residueMass x n) z := by
    unfold firstMass oddPull
    by_cases h : z%3 = 2
    · rw [ite_eq_left h]
      unfold residueMass digitLaw ObservedEntropy.dist
      rw [← tsum_mul_left]
      apply tsum_congr
      intro u
      simp [geom,digit_odd,h,mul_ite]
    simp [digit_odd,h]
  have next (i : ℕ) : firstMass x n z (i+1) = (1-p) * firstMass x n (2*z) i := by
    unfold firstMass
    rw [← tsum_mul_left]
    apply tsum_congr
    intro u
    simp only [geom,digit_double,pow_succ]
    split <;> ring
  have all := firstMass_sum hx n z
  rw [← all.tsum_eq,all.summable.tsum_eq_zero_add,first]
  simp_rw [next]
  rw [tsum_mul_left,(firstMass_sum hx n (2*z)).tsum_eq,add_comm]

/-- Every gap list gives the unique class at precision zero. -/
theorem residue_zero {x : Law} (hx : Stationary x) (z : ℕ) :
    residueMass x 0 z = 1 := by
  have eq (w : Word 0) : digits 0 w = (z : ZMod (3^0)) := Subsingleton.elim (α := ZMod 1) _ _
  simpa only [residueMass,digitLaw,ObservedEntropy.dist,eq,↓reduceIte] using
    (Word.total hx 0).tsum_eq

/-- At every positive precision nonunit cylinders are empty. -/
theorem residue_nonunit (x : Law) (n z : ℕ) (hz : z%3 = 0) :
    residueMass x (n+1) z = 0 := by
  have ne (u : Word (n+1)) : digits (n+1) u ≠ (z : ZMod (3^(n+1))) := by
    intro h
    have e : Quarter.value u ≡ z [MOD 3^(n+1)] :=
      (ZMod.natCast_eq_natCast_iff ..).mp ((ZMod.natCast_zmod_val _).trans h)
    exact Quarter.unit_value u (Eq.trans (e.of_dvd (dvd_pow_self _ (by omega))) hz)
  simp [residueMass,digitLaw,ObservedEntropy.dist,ne]

/-- Each cylinder is a probability, including the trivial cylinder. -/
theorem residue_bounds {x : Law} (hx : Stationary x) (n z : ℕ) :
    residueMass x n z ∈ Set.Icc (0:ℝ) 1 :=
  probability (digits n) (Word.total hx n) (fun _ => (hx.2.1 _).1) _

/-- Arithmetic congruence is all that matters to a cylinder. -/
theorem mass_digits (x : Law) (n : ℕ) : OnDigits n (residueMass x n) := by
  intro z y h
  unfold residueMass
  rw [(ZMod.natCast_eq_natCast_iff ..).mpr h]

/-- At p=1/4 three lifts compensate for the difference between the two
branch probabilities. Both coefficients are then exactly 3/4. -/
theorem density_step (n z : ℕ) :
    residueDensity (n+1) z = 3/4 * (residueDensity (n+1) (2*z) +
      oddPull (residueDensity n) z) := by
  have eq : ∀ i u, Quarter.law (i::u) = 1/4*(1-1/4)^i*Quarter.law u := by
    intro i u
    norm_num [Quarter.law,Quarter.gap]
  have step := residue_step (stationary Quarter.member) (1/4) eq n z
  unfold residueDensity cylinderMass
  unfold residueMass at step
  rw [step,pow_succ]
  unfold oddPull
  split <;> ring

/-- The extension by zero makes nonunits harmless in transfer identities. -/
theorem density_nonunit (n z : ℕ) (hz : z%3 = 0) :
    residueDensity (n+1) z = 0 := by
  have h : cylinderMass (n+1) z = 0 := residue_nonunit _ n z hz
  rw [residueDensity,h,mul_zero]

/-- Average value on the trivial quotient, with zero on nonunits. -/
theorem density_zero (z : ℕ) : residueDensity 0 z = 2/3 := by
  have h : cylinderMass 0 z = 1 := residue_zero (stationary Quarter.member) z
  rw [residueDensity,h,pow_zero,mul_one,mul_one]

end Collatz.InverseTree
