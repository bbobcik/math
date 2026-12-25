import Profile.Trits

/-!
# The ternary partitions underlying the class averages

At the first digit only 1 and 2 occur. Every later refinement splits
a class into three. The class representatives are the same signed lifts
as in the imported identity W_child_sum. They are *not* representatives
of a single fixed finite level in the tree.

All group translations preserve agreement to a fixed precision.
This gives equal Haar masses for the parts of each partition.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Finset
open Ternary.Critical (Target child child_val)

/-- Using the chosen integer lift turns membership into divisibility. -/
theorem mem_cylinder (n : ℕ) (u : Roots) (x : Target) :
    u ∈ cylinder n x ↔ (3:ℤ)^(n+1) ∣ (representative n u).val - x.val := by
  rw [← cast_eq_digits]
  change digits n u = _ ↔ _
  rw [show digits n u = ((representative n u).val : ZMod _) from mem_representative n u]

/-- Every unit begins in exactly one of the classes of 1 and 2. -/
theorem first_classes :
    let a : Target := ⟨1,by decide⟩
    let b : Target := ⟨2,by decide⟩
    cylinder 0 a ∪ cylinder 0 b = Set.univ ∧ Disjoint (cylinder 0 a) (cylinder 0 b) := by
  constructor
  · ext u
    have hu := (representative 0 u).property
    simp only [Set.mem_union,mem_cylinder,zero_add,pow_one,Set.mem_univ,iff_true]
    omega
  · rw [Set.disjoint_left]
    intro u
    simp only [mem_cylinder,zero_add,pow_one]
    omega

/-- At each later digit we have three children. The extra digit is
the quotient of the signed displacement by the old modulus, reduced
modulo three. Using Euclidean remainder works for negative shifts too. -/
theorem cylinder_union (n : ℕ) (x : Target) :
    cylinder n x = ⋃ i ∈ range 3, cylinder (n+1) (child n x i) := by
  ext u
  simp only [Set.mem_iUnion,mem_range]
  constructor
  · intro hu
    obtain ⟨a,ha⟩ := same_class hu (Nat.le_succ n)
    -- The remainder selects the child. The quotient witnesses
    -- divisibility of the remaining displacement by the new modulus.
    refine ⟨(a%3).toNat,by omega,?_⟩
    rw [mem_cylinder,child_val,pow_succ]
    refine ⟨a/3,?_⟩
    have h : (representative (n+1) u).val - x.val =
        (3:ℤ)^(n+1) * (↑(a%3).toNat + 3*(a/3)) := by
      rw [ha]
      congr 1
      omega
    linarith only [h]
  · rintro ⟨i,_,hu⟩
    have h := fewer_digits (Nat.le_succ n) u _ hu
    change digits n u = _
    rw [h,cast_eq_digits,child_val,add_sub_cancel_left]
    exact dvd_mul_left _ _

/-- Two child classes can intersect only if the two extra digits
coincide. This is the disjointness needed for additivity of integrals. -/
theorem cylinder_disjoint (n : ℕ) (x : Target) :
    (↑(range 3) : Set ℕ).PairwiseDisjoint (fun i => cylinder (n+1) (child n x i)) := by
  intro i hi j hj hne
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  apply Set.disjoint_left.mpr
  intro u hui huj
  -- Subtract the two congruences at precision n+2. The common
  -- offset disappears, leaving 3^(n+1) times a digit difference.
  have hd := dvd_sub ((mem_cylinder _ _ _).mp hui) ((mem_cylinder _ _ _).mp huj)
  rw [child_val,child_val,pow_succ,
    show (representative (n+1) u).val - (x.val+i*3^(n+1)) -
        ((representative (n+1) u).val - (x.val+j*3^(n+1))) =
      (3:ℤ)^(n+1)*((j:ℤ)-i) by ring] at hd
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) hd
  omega

/-- Translation by y/x carries the cylinder of x to that of y.
Cancel in the finite ring using that the multiplier is a unit.
No field property of a higher prime-power quotient is required. -/
theorem translate_class (n : ℕ) (x y : Target) :
    (fun u => embed y * (embed x)⁻¹ * u) ⁻¹' cylinder n y = cylinder n x := by
  let v := embed y * (embed x)⁻¹
  have hu : IsUnit (digits n v) := v.isUnit.map (PadicInt.toZModPow _)
  have he (u) : digits n (v*u) = digits n v * digits n u := by simp [digits]
  have hv : digits n v * (x.val : ZMod (3^(n+1))) = (y.val : ZMod (3^(n+1))) := by
    rw [← digits_embed,← he]
    simp [v,digits_embed]
  ext u
  change digits n (v*u) = (y.val : ZMod _) ↔ digits n u = (x.val : ZMod _)
  rw [he,← hv,hu.mul_right_inj]

end Collatz.Profile
