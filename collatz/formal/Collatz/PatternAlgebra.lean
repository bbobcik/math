module

public import Collatz.PatternStatement
public import Collatz.GapBits
public import Collatz.TiltedGaps
import Mathlib.Tactic.Ring

/-! Algebra of Bernoulli cylinders and an induction reducing arbitrary bit
patterns to anchored complete gap words. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords

/-- Independent bit probabilities multiply when words are concatenated. -/
theorem patternProb_append (p : ℝ) (u v : List Bool) :
    patternProb p (u++v) = patternProb p u * patternProb p v := by
  have hu : u.count true ≤ u.length := List.count_le_length
  have hv : v.count true ≤ v.length := List.count_le_length
  unfold patternProb
  rw [List.count_append,List.length_append,show u.length+v.length-(u.count true+v.count true) =
    (u.length-u.count true)+(v.length-v.count true) by omega,pow_add,pow_add]
  ring

/-- Marginalizing the first bit leaves the probability of the suffix. -/
theorem patternProb_left (p : ℝ) (u : List Bool) :
    patternProb p (false::u) + patternProb p (true::u) = patternProb p u := by
  change patternProb p ([false]++u) + patternProb p ([true]++u) = _
  rw [patternProb_append,patternProb_append]
  simp [patternProb]
  ring

/-- Marginalizing the last bit leaves the probability of the prefix. -/
theorem patternProb_right (p : ℝ) (u : List Bool) :
    patternProb p (u++[false]) + patternProb p (u++[true]) = patternProb p u := by
  rw [patternProb_append,patternProb_append]
  simp [patternProb]
  ring

/-- Encoding respects concatenation of completed gaps. -/
private theorem bits_append (u v : List ℕ) : gapBits (u++v) = gapBits u ++ gapBits v := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [gapBits,ih,List.append_assoc]

/-- A word ending in true consists of completed gap blocks. -/
private theorem ending_true (b : List Bool) : ∃ u : List ℕ, b++[true] = gapBits u := by
  obtain ⟨u,n,e⟩ := anchored_form b
  refine ⟨u++[n],?_⟩
  rw [e,bits_append]
  simp [gapBits,List.append_assoc]

/-- An anchored bit cylinder is the initial one times the geometric gap law. -/
theorem patternProb_anchor (D : Tilt) (u : List ℕ) :
    patternProb D.p (true::gapBits u) = D.p * D.law u := by
  have law : patternProb D.p (gapBits u) = D.law u := by
    induction u with
    | nil => simp [gapBits,patternProb,Tilt.law]
    | cons i u ih =>
      rw [gapBits,patternProb_append]
      have rep : patternProb D.p (List.replicate i false) = (1-D.p)^i := by
        have zero : (List.replicate i false).count true = 0 := by
          induction i with
          | zero => rfl
          | succ i ih => simp [List.replicate_succ,ih]
        simp [patternProb,zero]
      have head : patternProb D.p (true::gapBits u) = D.p*patternProb D.p (gapBits u) := by
        change patternProb D.p ([true]++gapBits u) = _
        rw [patternProb_append]
        simp [patternProb]
      rw [rep,head,ih]
      simp only [Tilt.law,List.map_cons,List.prod_cons,Tilt.gap]
      ring
  change patternProb D.p ([true]++gapBits u) = _
  rw [patternProb_append,law]
  simp [patternProb]

/-- To prove every pattern, it suffices to prove complete gap words and
remove a false bit from either boundary using the two neighboring patterns. -/
theorem pattern_induction (P : List Bool → Prop) (nil : P [])
    (anchor : ∀ u : List ℕ, P (true :: gapBits u))
    (left : ∀ u : List Bool, P u → P (true::u) → P (false::u))
    (right : ∀ u : List Bool, P u → P (u++[true]) → P (u++[false])) :
    ∀ b : List Bool, P b := by
  intro b
  induction h : b.length using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    cases b with
    | nil => exact nil
    | cons c b =>
      cases c with
      | false =>
        apply left
        · apply ih b.length (by simp at h; omega) b rfl
        · -- A true-leading word is either already anchored or ends in false.
          cases b using List.reverseRecOn with
          | nil => simpa [gapBits] using anchor []
          | append_singleton v x =>
            cases x with
            | true =>
              obtain ⟨u,e⟩ := ending_true v
              rw [e]
              exact anchor u
            | false =>
              apply right (true::v)
              · apply ih (true::v).length (by simp only [List.length_cons,List.length_append] at h ⊢; omega) (true::v) rfl
              · obtain ⟨u,e⟩ := ending_true v
                simpa [e] using anchor u
      | true =>
        cases b using List.reverseRecOn with
        | nil => simpa [gapBits] using anchor []
        | append_singleton v x =>
          cases x with
          | true =>
            obtain ⟨u,e⟩ := ending_true v
            rw [e]
            exact anchor u
          | false =>
            apply right (true::v)
            · apply ih (true::v).length (by simp only [List.length_cons,List.length_append] at h ⊢; omega) (true::v) rfl
            · obtain ⟨u,e⟩ := ending_true v
              simpa [e] using anchor u

end Collatz.InverseTree
