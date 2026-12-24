module

public import Collatz.ExtremeEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A charged entropy can have a compact maximizing face even though the
set of finite-mean stationary laws is noncompact. If all extreme members
of this face agree, every cylinder has the same maximum and minimum
there. This gives uniqueness without a decomposition theorem. -/

@[expose] public section
noncomputable section
namespace StationaryWords
open Real

/-- An upper bound checked only on extreme laws holds on the whole
domain. Equality forces the prescribed law when it does so on extremes. -/
theorem unique_pressure {s : ℝ} (hs : 0 < s) {C : ℝ} {ν : Law}
    (ext : ∀ x ∈ domain, Extreme domain x →
      rate residual x - s * mean x ≤ C ∧ (C ≤ rate residual x - s * mean x → x = ν))
    {x : Law} (hx : x ∈ domain) :
    rate residual x - s * mean x ≤ C ∧ (C ≤ rate residual x - s * mean x → x = ν) := by
  let f (z : Law) := rate residual z - s * mean z
  have cap (y : Law) (hy : y ∈ domain) : f y ≤ C := by
    obtain ⟨z,hz,maximum,ex⟩ := optimizer blocks.cap blocks.upper blocks.affine hs
    exact (show f y ≤ f z from maximum hy).trans (ext z hz ex).1
  refine ⟨cap x hx,?_⟩
  intro hi
  let S := {z ∈ domain | C ≤ f z}
  have compactS : IsCompact S := level_compact blocks.cap blocks.upper hs C
  have mem : x ∈ S := ⟨hx,hi⟩
  -- A split of an optimizer must stay in the same face. Otherwise one
  -- component would strictly exceed the established upper bound.
  have lift (z : Law) (hz : z ∈ S) (ex : Extreme S z) : Extreme domain z := by
    intro a ha b hb t ht ht' mix
    have e : C = t*f a + (1-t)*f b := by
      rw [le_antisymm hz.2 (cap z hz.1)]
      unfold f
      rw [blocks.affine z hz.1 a ha b hb t ht ht' mix,
        affine_mean z hz.1 a ha b hb t ht ht' mix]
      ring
    obtain ⟨ea,eb⟩ := ExtremeSelection.split_max ht ht' (cap a ha) (cap b hb) e
    exact ex a ⟨ha,ea.ge⟩ b ⟨hb,eb.ge⟩ t ht ht' mix
  funext u
  -- Select the largest signed cylinder value. The sign can be chosen
  -- independently for each cylinder.
  have bound (r : ℝ) : r*x u ≤ r*ν u := by
    obtain ⟨y,hy,maximal,ex⟩ := select (show S.Nonempty from ⟨x,mem⟩)
      (fun z => r*z u)
      (fun _ => compactS.inter_right (isClosed_le continuous_const
        (continuous_const.mul (continuous_apply _))))
      (by intro a _ b _ c _ t _ _ mix; rw [mix]; ring)
    rw [← (ext y hy.1 (lift y hy ex)).2 hy.2]
    exact maximal mem
  linarith [bound 1,bound (-1)]

end StationaryWords
