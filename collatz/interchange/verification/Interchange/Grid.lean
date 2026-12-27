module

public import Interchange.Tests
public import Interchange.Transfer

/-! Enumerating trials at a block boundary. In the first range the
gap itself can be enormous. The common residue of the original path
provides the spacing needed to count its discrepancies. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Classical

/-- All qualifying lifts give the same residue. A choice when no
lift qualifies has no effect on the application. -/
def eligibleLift (x : Word) (k : ℤ) (n : ℕ) :=
  realizes n x ∧ 3^k.toNat ∣ n+1

def remHeight (x : Word) (k : ℤ) :=
  if h : ∃ n, eligibleLift x k n then
    (height (Classical.choose h) x.length+1)%3^k.toNat else 0

theorem remHeight_eq {x : Word} {n : ℕ} {k : ℤ} (h : eligibleLift x k n) :
    remHeight x k = (height n x.length+1)%3^k.toNat := by
  have ex : ∃ n, eligibleLift x k n := ⟨_,h⟩
  rw [remHeight,dite_eq_left ex]
  let m := Classical.choose ex
  have hm : eligibleLift x k m := Classical.choose_spec ex
  have eq : m+1 ≡ n+1 [MOD 3^k.toNat] :=
    (Nat.modEq_zero_iff_dvd.mpr hm.2).trans (Nat.modEq_zero_iff_dvd.mpr h.2).symm
  change height m x.length+1 ≡ height n x.length+1 [MOD 3^k.toNat]
  apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow _ _)
  rw [shifted_affine hm.1,shifted_affine h.1]
  exact (eq.mul_left _).add_right _

/-- At later levels the enumeration uses unit spacing on the z axis.
At the first level it uses spacing 3^k. -/
def line (first : Bool) (x : Word) (k j : ℤ) : Trial :=
  ⟨k,if first then ↑(remHeight x k) + Trial.factor k*j else j⟩

def grid (first : Bool) (x : Word) (a : ℤ) (width radius : ℕ) : List Trial :=
  (List.range (width+1) ×ˢ List.range (2*radius+1)).map fun ij =>
    line first x (a+ij.1) (↑ij.2-radius)

theorem grid_member {first : Bool} {x : Word} {a : ℤ} {width radius : ℕ} {t : Trial} :
    t ∈ grid first x a width radius ↔
    a ≤ t.k ∧ t.k ≤ a+width ∧
    ∃ j : ℤ, -↑radius ≤ j ∧ j ≤ radius ∧ line first x t.k j = t := by
  simp only [grid,List.mem_map,Prod.exists,List.mem_product,List.mem_range]
  constructor
  · rintro ⟨i,j,⟨hi,hj⟩,rfl⟩
    dsimp only [line] at *
    refine ⟨by omega,by omega,↑j-radius,by omega,by omega,rfl⟩
  · rintro ⟨lo,hi,j,jl,jh,eq⟩
    refine ⟨(t.k-a).toNat,(j+radius).toNat,⟨by omega,by omega⟩,?_⟩
    rw [show a+↑(t.k-a).toNat=t.k by omega,show (↑(j+radius).toNat:ℤ)-radius = j by omega,eq]

theorem grid_size {R m n r : ℕ} (size : 4800 ≤ R) (narrow : r ≤ 130*R)
    (room : R+m+2 ≤ n) (x : Word) (a : ℤ) (first : Bool) :
    (grid first x a r (2^m)).length ≤ 2^n := by
  rw [grid,List.length_map,List.length_product,List.length_range,List.length_range]
  have low := scale_poly size (j := 1) (by decide)
  rw [pow_one] at low
  have p : 0 < 2^m := by positivity
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) room)
  rw [pow_add,pow_add,mul_assoc]
  exact Nat.mul_le_mul (by omega) (by omega)

def lowerGap (first : Bool) (R : ℕ) : ℤ :=
  if first then ↑(3*span R) else -↑R

def upperGap (first : Bool) (R : ℕ) : ℤ :=
  if first then ↑(3*span R) else ↑R

def width (first : Bool) (R r : ℕ) := if first then r else 2*R+r

def screens (first : Bool) (R : ℕ) (size : 4800 ≤ R) : Tests R where
  a := lowerGap first R
  b := upperGap first R
  narrow x := grid first x (lowerGap first R - R) (width first R R) (2^(13*R))
  wide x := grid first x (lowerGap first R - 128*R) (width first R (128*R)) (2^(267*R))
  nsize x := grid_size size (by unfold width; split <;> omega) (by omega) x _ _
  wsize x := grid_size size (by unfold width; split <;> omega) (by omega) x _ _
  nlow _ _ h := (grid_member.mp h).1
  wlow _ _ h := by
    have low := (grid_member.mp h).1
    unfold lowerGap at low
    unfold upperGap
    cases first <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega

end Collatz.Interchange
