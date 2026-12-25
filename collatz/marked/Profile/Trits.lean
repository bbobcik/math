import Profile.Extremes
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Units

/-!
# Relating integer roots to the compact group of ternary units

A level of depth n sees at most n+1 ternary digits, including the
unit test at the leaf. The index zero below therefore means one digit.
A cylinder is indexed by the same n as the class mean W n. Its center
may be any signed integer in the class.

We use the actual ring of 3-adic integers and its group of units.
Only the reduction maps into finite rings need to be locally constant.
We never have to choose an integer that represents an infinite string
of digits at *every* precision.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open PadicInt Filter
open Ternary.Critical (Target)
open scoped Topology

/-- All 3-adic units with their usual compact group topology. -/
abbrev Roots := ℤ_[3]ˣ

/-- An eligible integer becomes an invertible 3-adic integer.
Divisibility by 3 agrees on the two rings. -/
theorem integer_isUnit (x : Target) : IsUnit (x.val : ℤ_[3]) := by
  by_contra hn
  have hd := (norm_lt_one_iff_dvd _).mp (mem_nonunits.mp (mem_nonunits_iff.mpr hn))
  apply x.property
  simpa using (pow_p_dvd_int_iff (p:=3) 1 x.val).mp (by simpa using hd)

/-- Embed the signed integer roots. This includes negative representatives
and keeps the forward-count theorem available without a positivity assumption. -/
def embed (x : Target) : Roots := (integer_isUnit x).unit

/-- The reduction map at precision n+1 applied to the underlying ring element. -/
def digits (n : ℕ) (u : Roots) : ZMod (3^(n+1)) := toZModPow (n+1) u.val

/-- A root and its integer center have the same first n+1 trits. -/
def cylinder (n : ℕ) (x : Target) : Set Roots := {u | digits n u = (x.val : ZMod _)}

/-- The topology on units remembers the underlying ring coordinate.
A sufficiently small change in that coordinate has zero reduction. -/
theorem digits_local (n : ℕ) : IsLocallyConstant (digits n) := by
  have h : IsLocallyConstant (toZModPow (p:=3) (n+1)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    rw [Metric.eventually_nhds_iff]
    refine ⟨((3:ℕ):ℝ)^(-(↑(n+1:ℕ):ℤ)),by positivity,?_⟩
    intro y hy
    rw [dist_eq_norm] at hy
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow]
    exact (norm_le_pow_iff_mem_span_pow _ _).mp hy.le
  intro s
  exact (h s).preimage Units.continuous_val

/-- These classes can be integrated, and they have no boundary. -/
theorem cylinder_clopen (n : ℕ) (x : Target) : IsClopen (cylinder n x) :=
  (digits_local n).isClopen_fiber _

/-- Cast and reduce in either order. -/
theorem digits_embed (n : ℕ) (x : Target) : digits n (embed x) = (x.val : ZMod _) := by
  change toZModPow (p:=3) (n+1) (x.val : ℤ_[3]) = _
  rw [map_intCast]

/-- Passing to a coarser reduction preserves agreement with an integer. -/
theorem fewer_digits {n m : ℕ} (h : n ≤ m) (u : Roots) (x : ℤ)
    (hx : digits m u = (x : ZMod _)) : digits n u = (x : ZMod _) := by
  rw [digits,← cast_toZModPow _ (m+1) (by omega)]
  rw [← digits, hx]
  exact ZMod.cast_intCast (pow_dvd_pow _ (by omega)) x

/-- Equivalence with the divisibility test used by the integer modulus.
The difference is signed, even when both representatives are positive. -/
theorem cast_eq_digits (n : ℕ) (x y : ℤ) :
    (y : ZMod (3^(n+1))) = (x : ZMod _) ↔ (3:ℤ)^(n+1) ∣ y-x := by
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

/-- Choose the least nonnegative representative at each precision.
The first trit cannot be zero since ring homomorphisms preserve units. -/
def representative (n : ℕ) (u : Roots) : Target :=
  ⟨(digits n u).val, by
    have hr : digits n u = (((digits n u).val : ℤ) : ZMod _) := by simp
    have hs := fewer_digits (Nat.zero_le n) _ _ hr
    have hu : IsUnit (digits 0 u) := u.isUnit.map (toZModPow 1)
    rw [hs] at hu
    intro hd
    let : Nontrivial (ZMod (3^(0+1))) := inferInstanceAs (Nontrivial (ZMod 3))
    exact hu.ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hd))⟩

/-- The selected center represents this root, so its cylinder is nonempty. -/
theorem mem_representative (n : ℕ) (u : Roots) : u ∈ cylinder n (representative n u) := by
  simp [cylinder,representative]

/-- At every later precision the new representative still belongs to
the initial class. This lets us apply an integer estimate to a varying
sequence of representatives without losing any precision. -/
theorem same_class {u : Roots} {n m : ℕ} {x : Target} (hu : u ∈ cylinder n x)
    (h : n ≤ m) : (3:ℤ)^(n+1) ∣ (representative m u).val - x.val := by
  exact (cast_eq_digits n _ _).mp
    ((fewer_digits h u _ (mem_representative m u)).symm.trans hu)

end Collatz.Profile
