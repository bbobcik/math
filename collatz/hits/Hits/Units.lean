module

public import Hits.Count

/-! # Two finite unit calculations in Appendix A and Corollary 6.1 -/

@[expose] public section
namespace Collatz.Hits

/-- 43 is the inverse of 3 modulo 64. One of the first thirteen
inverse iterates has a visible triple. -/
theorem inverse_units (u : ℕ) (odd : u%2 = 1) :
    ∃ j, 1 ≤ j ∧ j ≤ 13 ∧ indicator ((43^j*u)%64) 6 = 1 := by
  have check : (List.range 32).all (fun i =>
      (List.range 13).any (fun j => indicator ((43^(j+1)*(2*i+1))%64) 6 == 1)) = true := by
    decide +kernel
  obtain ⟨j,hj,h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp check (u%64/2) (List.mem_range.mpr (by omega)))
  rw [List.mem_range] at hj
  refine ⟨j+1,by omega,by omega,?_⟩
  have eq : u ≡ 2*(u%64/2)+1 [MOD 64] := by unfold Nat.ModEq; omega
  rw [show 43^(j+1)*u%64 = _ from eq.mul_left (43^(j+1))]
  exact eq_of_beq h

/-- Each residue class of the three high bits occurs after the
translation. Only the low seven bits of the two operands matter. -/
theorem translated (u c : ℕ) (odd : u%2 = 1) :
    ∃ s < 8, 112 ≤ (c+3^(12*7*s)*u)%128 := by
  have check : (List.range 64).all (fun i => (List.range 128).all (fun b =>
      (List.range 8).any (fun s => 112 ≤ (b+3^(12*7*s)*(2*i+1))%128))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp check (u%128/2) (List.mem_range.mpr (by omega))
  obtain ⟨s,hs,e⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp h (c%128) (List.mem_range.mpr (by omega)))
  refine ⟨s,List.mem_range.mp hs,?_⟩
  have eq : u ≡ 2*(u%128/2)+1 [MOD 128] := by unfold Nat.ModEq; omega
  have a : c ≡ c%128 [MOD 128] := by unfold Nat.ModEq; omega
  rw [show (c+3^(12*7*s)*u)%128 = _ from a.add (eq.mul_left (3^(12*7*s)))]
  exact of_decide_eq_true e

end Collatz.Hits
