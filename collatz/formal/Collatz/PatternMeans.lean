module

public import Collatz.LayerMeans
public import Collatz.PatternAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover arbitrary binary patterns by splitting off one boundary bit.
Anchored patterns use the gap-cylinder theorem. For any one missing
boundary bit there is at most one unmatched occurrence per path. This
also treats the all-zero patterns without a tail truncation argument. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Filter Real Finset

/-- All sufficiently heavy subsets of a fixed-odd-count layer have close
mean counts per tick. The edge correction to the number of possible
starts will be made only after proving this for all patterns. -/
def StableMean (D : Tilt) (u : List Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → OnLarge D D.t (fun k s =>
    |hitSum u s - s.card*(k*patternProb D.p u)| ≤ s.card*(ε*k))

/-- The extension identity has at most one unmatched occurrence per
word, hence an error bounded by the sample size. -/
theorem hitSum_split {u v w : List Bool}
    (cut : ∀ b, hits v b + hits w b ≤ hits u b + 1 ∧ hits u b ≤ hits v b + hits w b + 1)
    (s : Finset (List Bool)) :
    |hitSum v s + hitSum w s - hitSum u s| ≤ (s.card:ℝ) := by
  unfold hitSum
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ s, (1:ℝ) := by
      apply sum_le_sum
      intro b _
      have h := cut b
      rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
      constructor <;> rw [add_comm 1] <;> exact_mod_cast (by omega)
    _ = _ := by simp

/-- Subtract one specified extension from the total to obtain the other.
The probability identity is exact and the edge error is sublinear. -/
theorem StableMean.split {D : Tilt} {u v w : List Bool}
    (prob : patternProb D.p v + patternProb D.p w = patternProb D.p u)
    (cut : ∀ b, hits v b + hits w b ≤ hits u b + 1 ∧ hits u b ≤ hits v b + hits w b + 1)
    (hu : StableMean D u) (hw : StableMean D w) : StableMean D v := by
  intro ε he
  have pos : 0 < ε/3 := by positivity
  apply (hu _ pos).combine (hw _ pos)
  have late : Tendsto (fun k : ℕ => ε/3*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop pos
  filter_upwards [late.eventually (eventually_ge_atTop 1)] with k big s a b
  have edge := abs_le.mp (hitSum_split cut s)
  have pay := mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α := ℝ) s.card)
  rw [← prob] at a
  rw [abs_le] at a b ⊢
  constructor <;> linarith

/-- Every binary pattern has the Bernoulli mean in all near-maximal
layers. This includes the empty pattern under the internal convention. -/
theorem stable_mean (D : Tilt) : ∀ u, StableMean D u := by
  apply pattern_induction
  · intro ε he
    refine ⟨1,one_pos,Eventually.of_forall ?_⟩
    intro k z m _ _ s hs _ _
    have e : hitSum [] s = s.card*(k:ℝ) := by
      unfold hitSum
      rw [sum_congr rfl (g := fun _ => (k:ℝ))
        (fun b hb => by rw [hits_nil,length_of_mem_paths (hs hb)]),sum_const,nsmul_eq_mul]
    simp only [e,patternProb,List.count_nil,List.length_nil,Nat.sub_zero,pow_zero,
      mul_one,sub_self,abs_zero]
    positivity
  · intro u ε he
    obtain ⟨η,pos,h⟩ := anchored_mean D le_rfl u he
    refine ⟨η,pos,?_⟩
    filter_upwards [h] with k hk z m hz mk s hs hc size
    rw [patternProb_anchor]
    exact (hk z m hz mk s hs hc size).2
  · intro u
    exact StableMean.split (patternProb_left D.p u) (hits_left u)
  intro u
  exact StableMean.split (patternProb_right D.p u) (hits_right u)

end Collatz.InverseTree
