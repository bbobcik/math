module

public import Collatz.GapBits
public import Collatz.ParityPaths
public import Collatz.GapFamilies

/-! Decode backward parity histories into completed gap words. A word with
no more odd branches ends with padding zeros; equal-depth histories cannot
collapse when their gap words agree. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords

/-- A Boolean word without true bits consists entirely of trailing zeros. -/
private theorem zero_bits (b : List Bool) (h : b.count true = 0) :
    ∃ n, b = List.replicate n false := by
  obtain ⟨u,n,e⟩ := anchored_form b
  have c := count_gapBits u n
  rw [← e, h] at c
  have : u = [] := List.eq_nil_of_length_eq_zero c.symm
  subst u
  exact ⟨n, by simpa [gapBits] using e⟩

/-- Decode one legal history. Its completed gaps have a common initial trit
residue and their total clock does not exceed the history length. -/
private theorem decode_path {k z m : ℕ} {b : List Bool} (hz : z%3 ≠ 0)
    (hb : b ∈ paths k z) (hc : b.count true = m) :
    ∃ w : Word m, Word.ticks m w ≤ k ∧ (z : ZMod (3^m)) = digits m w ∧
      ∃ n, b = gapBits (Word.list m w) ++ List.replicate n false := by
  induction k generalizing z m b with
  | zero =>
    have e : b = [] := by simpa [paths] using hb
    subst b
    simp only [List.count_nil] at hc
    subst m
    refine ⟨(), by simp [Word.ticks], ?_, 0, by simp [Word.list, gapBits]⟩
    apply (digits_spec _ _ _).mpr
    simp [Word.list, GapBias.cost, GapBias.bias, Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    cases m with
    | zero =>
      obtain ⟨n,e⟩ := zero_bits b hc
      refine ⟨(), by simp only [Word.ticks]; positivity, ?_, n, by simpa [Word.list, gapBits] using e⟩
      apply (digits_spec _ _ _).mpr
      simp [Word.list, GapBias.cost, GapBias.bias, Nat.ModEq, Nat.mod_one]
    | succ m =>
      cases b with
      | nil => simp at hc
      | cons a b =>
        cases a with
        | false =>
          have hu : (2*z)%3 ≠ 0 := by omega
          have hp := (mem_false k z b).mp hb
          have cnt : b.count true = m+1 := by simpa using hc
          obtain ⟨w, wt, wd, n, e⟩ := ih hu hp cnt
          refine ⟨(w.1+1,w.2), ?_, more_time w wd, n, ?_⟩
          · change ((↑(w.1+1:ℕ):ℝ)+1) + Word.ticks m w.2 ≤ (↑(k+1:ℕ):ℝ)
            change ((↑w.1:ℝ)+1) + Word.ticks m w.2 ≤ (↑k:ℝ) at wt
            push_cast
            linarith
          · simpa [Word.list, gapBits, List.replicate_succ] using congrArg (List.cons false) e
        | true =>
          obtain ⟨leg,hp⟩ := (mem_true k z b).mp hb
          have cnt : b.count true = m := by simp at hc; omega
          obtain ⟨w,wt,wd,n,e⟩ := ih leg.2 hp cnt
          have step : 2^(0+1)*z = 1+3*oddParent z := by
            have q := leg.1
            unfold oddParent
            omega
          refine ⟨(0,w), ?_, first_gap w step wd, n, ?_⟩
          · change ((↑(0:ℕ):ℝ)+1) + Word.ticks m w ≤ (↑(k+1:ℕ):ℝ)
            push_cast
            linarith
          · simpa [Word.list, gapBits] using congrArg (List.cons true) e

/-- Equal gap words have equal lengths before padding, so equal-depth padded
encodings are identical. -/
private theorem same_padded {u : List ℕ} {n m : ℕ}
    (h : (gapBits u ++ List.replicate n false).length =
      (gapBits u ++ List.replicate m false).length) : n = m := by
  simp at h
  omega

/-- Distinct equal-depth parity paths yield distinct gap words. All decoded
words have the same number of gaps, fit the clock, and share the root trits. -/
theorem family_paths {k z m : ℕ} {s : Finset (List Bool)} (hz : z%3 ≠ 0)
    (hs : s ⊆ paths k z) (hc : ∀ b ∈ s, b.count true = m) :
    ∃ U : ↥s → Word m, Function.Injective U ∧ (∀ j, Word.ticks m (U j) ≤ k) ∧
      (∀ a b, digits m (U a) = digits m (U b)) ∧
      ∀ j : ↥s, ∃ n : ℕ, j.val = gapBits (Word.list m (U j)) ++ List.replicate n false := by
  have choose (j : ↥s) := decode_path hz (hs j.property) (hc j.val j.property)
  let U : ↥s → Word m := fun j => Classical.choose (choose j)
  have cert (j : ↥s) := Classical.choose_spec (choose j)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro a b e
    obtain ⟨n,ha⟩ := (cert a).2.2
    obtain ⟨p,hb⟩ := (cert b).2.2
    change a.val = gapBits (Word.list m (U a)) ++ List.replicate n false at ha
    change b.val = gapBits (Word.list m (U b)) ++ List.replicate p false at hb
    have hl : a.val.length = b.val.length :=
      (length_of_mem_paths (hs a.property)).trans (length_of_mem_paths (hs b.property)).symm
    rw [ha,hb,e] at hl
    have np := same_padded hl
    apply Subtype.ext
    rw [ha,hb,e,np]
  · intro j
    exact (cert j).1
  · intro a b
    exact (cert a).2.1.symm.trans (cert b).2.1
  · intro j
    exact (cert j).2.2

end Collatz.InverseTree
