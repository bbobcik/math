module

public import Collatz.ParityPatterns
public import Collatz.LeafParity
public import Collatz.ReversePattern
public import Collatz.TernaryUnit

/-! No path of k ticks can distinguish two roots with the same k+1
low trits. Thus the same exponential estimate applies to ternary units,
including those with no natural representative. Reversal of the word
reflects the offending intervals. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset Filter Real
open scoped Classical

/-- Finite precision determines the entire set of legal branch words,
including the survival test on the last trit. -/
theorem paths_congr {k x y : ℕ} (h : x ≡ y [MOD 3^(k+1)]) :
    paths k x = paths k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [paths_succ,paths_succ,ih ((h.mul_left 2).of_dvd (pow_dvd_pow _ (Nat.le_succ _)))]
    by_cases b : legal x
    · obtain ⟨hy,e⟩ := branch_congr h b
      rw [ite_eq_left b,ite_eq_left hy,ih e]
    have hy : ¬legal y := fun v => b (branch_congr h.symm v).1
    rw [ite_eq_right b,ite_eq_right hy]

/-- At every higher precision the tree is independent of the chosen
representative of the ternary root. -/
theorem TernaryUnit.paths_eq (x : TernaryUnit) {k n : ℕ} (h : k+1 ≤ n) :
    paths k (x.val n) = paths k (x.val (k+1)) :=
  paths_congr ((x.project h).trans (Nat.mod_eq_of_lt (x.lt _)).symm)

/-- Uniformity over arbitrary compatible towers, even when both the
tower and its working precision depend on k. -/
theorem ternary_patterns (u : List Bool) (hu : 0 < u.length)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ x : TernaryUnit, ∀ n ≥ k+1,
      ((exceptions u (1/4) ε δ k (x.val n)).card : ℝ) /
        (leaves k (x.val n) : ℝ) ≤ exp (-c*k) := by
  obtain ⟨c,pos,h⟩ := parityPatterns u hu ε δ he hd
  refine ⟨c,pos,?_⟩
  filter_upwards [h] with k hk x n hn
  unfold exceptions
  rw [← card_paths,x.paths_eq hn,card_paths]
  exact hk _ (x.unit _)

/-- Reading from leaf to root tests the reversed pattern on a backward
path. This still samples leaves with a prescribed endpoint. -/
theorem reverse_patterns (u : List Bool) (hu : 0 < u.length)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 →
      (((paths k z).filter (fun b => badInterval u (1/4) ε δ k b.reverse)).card : ℝ) /
        (leaves k z : ℝ) ≤ exp (-c*k) := by
  obtain ⟨c,pos,h⟩ := parityPatterns u.reverse (by simpa using hu) ε δ he hd
  refine ⟨c,pos,?_⟩
  filter_upwards [h] with k hk z hz
  have eq : (paths k z).filter (fun b => badInterval u (1/4) ε δ k b.reverse) =
      exceptions u.reverse (1/4) ε δ k z := by
    ext b
    simp only [exceptions,mem_filter]
    exact and_congr_right (fun hb => badInterval_reverse (length_of_mem_paths hb))
  rw [eq]
  exact hk z hz

/-- Fraction of leaves with a frequency error on the entire path. -/
def errorFraction (u : List Bool) (ε : ℝ) (k z : ℕ) : ℝ :=
  (((paths k z).filter (fun b => ε < |frequency u b - patternProb (1/4) u|)).card : ℝ) /
    (leaves k z : ℝ)

/-- The empirical frequency converges in probability for every sequence
of eligible roots. In particular the root may be fixed. -/
theorem pattern_limit (u : List Bool) (hu : 0 < u.length) {ε : ℝ} (he : 0 < ε)
    (z : ℕ → Root) :
    Tendsto (fun k => errorFraction u ε k (z k).val) atTop (nhds 0) := by
  obtain ⟨c,pos,h⟩ := parityPatterns u hu ε 1 he one_pos
  have decay : Tendsto (fun k : ℕ => exp (-c*k)) atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_mul] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop pos))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
  · exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [h] with k hk
  apply le_trans _ (hk _ (z k).property)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  simp only [exceptions,mem_filter] at hb ⊢
  refine ⟨hb.1,0,k,by omega,by simp,?_⟩
  rw [List.drop_zero,List.take_of_length_le (length_of_mem_paths hb.1).le]
  exact hb.2

/-- An equivalent experiment expressed directly on distinct integers x
with x prime to three and tick^[k] x = z. The recorded parities are now
in ordinary forward order. Sampling remains conditional on this endpoint. -/
theorem leaf_patterns (u : List Bool) (hu : 0 < u.length)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 →
      (((inputs k z).filter (fun x => badInterval u (1/4) ε δ k (forwardBits k x))).card : ℝ) /
        ((inputs k z).card : ℝ) ≤ exp (-c*k) := by
  obtain ⟨c,pos,h⟩ := reverse_patterns u hu he hd
  refine ⟨c,pos,?_⟩
  filter_upwards [h] with k hk z hz
  have cap := hk z hz
  rw [← leaf_words k z hz,filter_image,card_image_iff.mpr
    ((leaf_words_inj k z hz).mono (coe_subset.mpr (filter_subset _ _)))] at cap
  rw [card_inputs k z hz]
  simpa only [List.reverse_reverse] using cap

end Collatz.InverseTree
