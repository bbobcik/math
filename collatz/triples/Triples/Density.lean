module

public import Triples.WidePath
import Mathlib.Tactic.Linarith

/-!
# A finite set receives most visits (Section 7)

Choose r independently of the trajectory and its large scale m.
At each large state, the previous 2r inputs incur a cost of at least
4Er. Summing these costs counts any input at most 2r times.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- A fixed scale for bounding the exceptional proportion by 1/E. -/
theorem fixed_scale {β c : ℝ} (hb : 0 < β) (hc : 0 < c) (M E : ℕ) :
    ∃ r : ℕ, 0 < r ∧ M ≤ r ∧ ((4*E*r : ℕ) : ℝ) ≤ c*mass β r := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((4*E/c : ℝ)^β⁻¹)
  let r := max (M+1) k
  have le : k ≤ r := le_max_right _ _
  have bound := Real.rpow_le_rpow (by positivity)
    (hk.le.trans (Nat.cast_le.mpr le)) hb.le
  rw [Real.rpow_inv_rpow (by positivity) hb.ne',div_le_iff₀ hc] at bound
  refine ⟨r,by unfold r; omega,by unfold r; omega,?_⟩
  push_cast
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg r)]

/-- Bound the number of large representatives in the suffix.
No distinctness or periodicity assumption is used. -/
theorem Suffix.few_large {x s : ℕ → ℕ} {N K m a M r E : ℕ} {β c : ℝ}
    (path : Suffix x s N K m a) (localEstimate : LocalBound β c M)
    (p : Diagram x s N) (wide : 256*m ≤ K)
    (rp : 0 < r) (big : M ≤ r) (small : r ≤ m)
    (scale : ((4*E*r : ℕ) : ℝ) ≤ c*mass β r) (cheap : cost x K N ≤ 2*N) :
    E*(largeRows x N K m a r).card ≤ N := by
  let I := largeRows x N K m a r
  let f := fun t => t-2*r
  have valid : ∀ t ∈ I, 2*r ≤ t ∧ t < N := by
    intro t ht
    obtain ⟨mem,early,_⟩ := mem_filter.mp ht
    exact ⟨by omega,mem_range.mp mem⟩
  have inj : Set.InjOn f I := by
    intro i hi j hj eq
    have := valid i hi
    have := valid j hj
    unfold f at eq
    omega
  have sub : I.image f ⊆ range (N-2*r) := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    have := valid t ht
    exact mem_range.mpr (by unfold f; omega)
  have spent : (I.image f).card*(4*E*r) ≤ 2*r*cost x K N := by
    refine expensive (fun _ _ h _ => cost_time x K h) sub ?_
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    have costAt := scale.trans (path.expense localEstimate p wide (by omega) big small ht)
    rw [cost_split,Nat.add_sub_cancel_left]
    exact_mod_cast costAt
  rw [card_image_of_injOn inj] at spent
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*r)
  change 4*r*(E*I.card) ≤ _
  linarith only [spent,Nat.mul_le_mul_left (2*r) cheap]

/-- On a stretch with distinct states, every row far enough from
entry is either exceptional or one of a bounded set. -/
theorem distinct_length {z : ℕ → ℤ} {u v A : ℕ} {I : Finset ℕ}
    (inj : ∀ i j, u ≤ i → i < j → j < v → z i ≠ z j)
    (small : ∀ i, u ≤ i → i < v → i ∉ I → |z i| ≤ 2^A) :
    v ≤ u+I.card+capacity A := by
  let J := Ico u v \ I
  have sub : J.image z ⊆ Icc (-(2:ℤ)^A) (2^A) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨mem,notMem⟩ := mem_sdiff.mp hi
    exact mem_Icc.mpr (abs_le.mp (small i (mem_Ico.mp mem).1 (mem_Ico.mp mem).2 notMem))
  have one : Set.InjOn z J := by
    intro i hi j hj eq
    obtain ⟨il,ih⟩ := mem_Ico.mp (mem_sdiff.mp hi).1
    obtain ⟨jl,jh⟩ := mem_Ico.mp (mem_sdiff.mp hj).1
    rcases lt_trichotomy i j with l | e | g
    · exact (inj i j il l jh eq).elim
    · exact e
    · exact (inj j i jl g ih eq.symm).elim
  have bound : J.card ≤ capacity A := (card_image_of_injOn one).symm.le.trans (card_le_card sub)
  have rest : Ico u v ⊆ J ∪ I := by
    intro i hi
    by_cases inside : i ∈ I
    · exact mem_union_right _ inside
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,inside⟩)
  have h := (card_le_card rest).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h
  omega

end Collatz.Triples
