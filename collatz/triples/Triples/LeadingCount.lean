module

public import Triples.Leading
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Many changes in leading words (Section 5)

In 64L steps we can count a rectangle of 4L by 4L positions between
the two extreme changes. This is enough for the area hypothesis with
m = 128L. In this application the upper quotient is zero, so we may
take n = 0 independently of the size of the gaps.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset

/-- Enlarging the observed rectangle cannot reduce the count. -/
theorem census_mono {x : ℕ → ℤ} {lo hi t l h T : ℕ}
    (left : l ≤ lo) (right : hi ≤ h) (time : t ≤ T) :
    census x lo hi t ≤ census x l h T := by
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (range_mono time) (fun _ _ _ => Nat.zero_le _))
  intro i _
  apply card_le_card
  intro j hj
  obtain ⟨a,b,c⟩ := mem_changes.mp hj
  exact mem_changes.mpr ⟨left.trans a,b.trans right,c⟩

/-- The area contributed by the block immediately before time T. -/
private theorem block_area {w : ℕ → ℕ} {L T : ℕ} (size : 4*L ≤ T)
    (block : ∀ i, T-4*L ≤ i → i < T → 4*L ≤ w i) :
    2*(1/2048 : ℝ)*(128*L : ℕ)*(128*L : ℕ) ≤ ((∑ i ∈ range (T+1), w i : ℕ) : ℝ) := by
  have lower : (∑ _i ∈ Ico (T-4*L) T, 4*L) ≤ ∑ i ∈ range (T+1), w i := by
    refine le_trans (sum_le_sum (g := w) ?_) (sum_le_sum_of_subset_of_nonneg
      ?_ (fun _ _ _ => Nat.zero_le _))
    · intro i hi
      exact block i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_lt (mem_Ico.mp hi).2)
  rw [sum_const,Nat.card_Ico,Nat.sub_sub_self size,smul_eq_mul] at lower
  apply le_trans _ (Nat.cast_le.mpr lower)
  push_cast
  exact le_of_eq (by ring)

/-- Leading words of any sequence of triplings starting at one.
All constants precede the choice of trajectory, including its carries. -/
theorem leading_count {β : ℝ} (hb : 0 < β) (hb1 : β < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) (x : ℕ → ℤ), 0 < L → x 0 = 1 →
      (∀ i < 64*L, TripleStep (x i) (x (i+1))) →
      c * mass β (128*L) ≤ (census x 1 (128*L+1) (64*L+1) : ℝ) := by
  obtain ⟨ρ,c,hr,hc,count⟩ := trajectory_count hb hb1 (by norm_num : (0 : ℝ) < 1/2048)
  refine ⟨c,hc,?_⟩
  intro L x pos one step
  choose! b d info using fun i (h : i ≤ 64*L) => extreme_marks (leading_growth one step i h)
  obtain ⟨T,ht,size,block⟩ := usable_block pos step b (fun i h => (info i h).1)
    (fun i h => (info i h).2.1) (by
      intro i hi
      obtain ⟨_,_,_,_,a,_,z,_⟩ := info i hi
      exact a.trans z)
  let w := fun i => d i - b i
  have area := block_area (w := w) size (by
    intro i start stop
    have := block i start stop
    have := (info i (by omega)).2.2.2.2.2.1
    unfold w
    omega)
  apply le_trans _ (Nat.cast_le.mpr (census_mono le_rfl le_rfl (Nat.succ_le_succ ht)))
  apply count (128*L) T 1 (128*L+1) (128*L+1) 0 x w (by omega) (by omega)
    (by simp; positivity) (fun i h => step i (by omega)) _ area
  intro i hi
  obtain ⟨mb,flat,md,zero,bd,_,z,top⟩ := info i (by omega)
  have := mb.1
  refine ⟨⟨b i,d i,mem_changes.mpr ⟨by omega,by omega,mb⟩,
    mem_changes.mpr ⟨by omega,by omega,md⟩,by unfold w; omega,?_,Or.inr zero⟩,
    fun _ _ _ h _ => by omega⟩
  intro j hj
  have m := (mem_changes.mp hj).2.2
  exact ⟨le_of_not_gt (fun h => flat j m.1 h m),top j m⟩

end Collatz.Triples
