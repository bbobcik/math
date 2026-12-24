module

public import Collatz.AffineMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the integer bias from ternary digits

How many trits cover a random integer bias? On the recoverable
part the total logarithmic ambiguity costs at most one nat. On the
rest we charge the original surprise to the time and fraction tails.
-/

@[expose] public section
noncomputable section
namespace Information.Sample
open Real Finset ObservedEntropy

/-- An observation which is injective on the good outcomes loses at
most one nat plus their complement's contribution to input entropy.
Only a summable majorant on that complement is needed. -/
theorem recovery_bound {X A : Type} [DecidableEq A] (s : Sample X) (a : X → A)
    (good : X → Prop) (inj : ∀ x y, good x → good y → a x = a y → x = y)
    {f : X → ℝ} {S : ℝ} (pos : ∀ x, 0 ≤ f x) (total : HasSum f S)
    (bad : ∀ x, ¬good x → negMulLog (s.p x) ≤ f x) :
    (∑' x, negMulLog (s.p x)) ≤ s.H a + S + 1 := by
  classical
  let g (x : X) := if good x then s.mass a x else 0
  have gp (x : X) : 0 ≤ g x := by
    unfold g
    split
    · exact (probability _ s.total s.pos _).1
    exact le_rfl
  -- Injectivity lets each retained outcome spend the mass of its image only once.
  have cap (u : Finset X) : ∑ x ∈ u, g x ≤ 1 := by
    have le := s.cells a ((u.filter good).image a) _ s.total s.pos (fun _ _ => le_rfl)
    rw [sum_image (by intro x hx y hy; exact inj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2),
      sum_filter] at le
    exact le
  apply le_trans _ (add_le_add_right (Real.tsum_le_of_sum_le gp cap) _)
  apply hasSum_le _ s.finite.hasSum (((s.sum a).add total).add (summable_of_sum_le gp cap).hasSum)
  intro x
  have pr := probability a s.total s.pos (a x)
  by_cases h : good x
  · have aux : negMulLog (s.p x) ≤ -s.p x * log (s.mass a x) + s.mass a x := by
      rcases (s.pos x).eq_or_lt with z | live
      · simpa [← z, mass] using pr.1
      by_cases eq : s.p x = s.mass a x
      · rw [negMulLog_def, eq]
        exact le_add_of_nonneg_right pr.1
      have t := FiniteEntropy.strict_loss live.le (s.live a live) eq
      unfold FiniteEntropy.loss at t
      linarith
    simp only [g, h, ↓reduceIte]
    linarith [pos x]
  have low : 0 ≤ -s.p x * log (s.mass a x) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (s.pos _)) (log_nonpos pr.1 pr.2)
  linarith [bad x h, gp x]

end Information.Sample

namespace StationaryWords.Quarter
open Information Real High Filter Topology TritStream
open scoped Classical

/-- One complete word of independent gaps. -/
def sample (m : ℕ) : Sample (Word m) where
  p u := law (Word.list m u)
  pos _ := (positive _).le
  total := Word.total bounded.1 m
  finite := Word.summable_entropy member m

/-- Time and the low r trits of the integer numerator. -/
def record {m : ℕ} (r : ℕ) (u : Word m) := (time u, low r (numerator u))

/-- The good part fits exactly. Equality of observations gives equality
of numerators and hence equality of the gap lists. -/
theorem records {t : ℕ} (ht : 0 < t) (u v : Word (200 * t))
    (hu : Word.ticks (200 * t) u ≤ (4 + 1 / 1000) * ↑(200 * t : ℕ) ∧ fraction u ≤ exp (↑(200 * t :
        ℕ) / 2000))
    (hv : Word.ticks (200 * t) v ≤ (4 + 1 / 1000) * ↑(200 * t : ℕ) ∧ fraction v ≤ exp (↑(200 * t :
        ℕ) / 2000))
    (eq : record (505 * t) u = record (505 * t) v) : u = v := by
  obtain ⟨clock, same⟩ := Prod.mk.inj eq
  unfold low at same
  rw [Nat.mod_eq_of_lt (fits ht u hu.1 hu.2), Nat.mod_eq_of_lt (fits ht v hv.1 hv.2)] at same
  exact Word.list_injective _ (List.reverse_injective (Collatz.GapBias.recover
    (by rw [List.length_reverse, List.length_reverse, Word.length, Word.length]) clock same))

/-- The extra constant pays for large fractions using their first moment. -/
theorem coverage {t : ℕ} (ht : 0 < t) :
    Word.joint law (200 * t) ≤ (sample (200 * t)).H (record (505 * t)) +
      (tailCost law (4 + 1 / 1000) (200 * t) + 20000) + 1 := by
  let m := 200 * t
  let high (u : Word m) := (4 + 1 / 1000) * ↑m < Word.ticks m u
  let f (u : Word m) := if high u then negMulLog (law (Word.list m u)) else 0
  have hf : Summable f := (Word.summable_entropy member m).indicator {u | high u}
  -- The first moment pays for the rare words outside the recovery range.
  obtain ⟨b, hb, s⟩ := fraction_mean m
  have p (u : Word m) := positive (Word.list m u)
  have nn (u : Word m) : 0 ≤ f u := by
    unfold f
    split
    · exact negMulLog_nonneg (p u).le (bounded.1.2.1 _).2
    exact le_rfl
  refine le_trans ((sample m).recovery_bound (record (505 * t)) _ (records ht) ?_
    (hf.hasSum.add (s.mul_left 20000)) ?_) ?_
  · intro u
    exact add_nonneg (nn u) (mul_nonneg (by norm_num) (mul_nonneg (p u).le (fraction_nonneg u)))
  · intro u bad
    change negMulLog (law (Word.list m u)) ≤ f u + 20000 * (law (Word.list m u) * fraction u)
    by_cases h : high u
    · rw [show f u = _ from ite_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (mul_nonneg (p u).le (fraction_nonneg
          u)))
    have a := le_of_not_gt h
    have big : exp (↑m / 2000) < fraction u := lt_of_not_ge fun l => bad ⟨a, l⟩
    have cost : -log (law (Word.list m u)) ≤ 20000 * fraction u := by
      rw [surprise]
      nlinarith [add_one_le_exp (↑m / 2000), Word.ticks_nonneg m u,
        log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),
        log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3), Nat.cast_nonneg (α := ℝ) m]
    rw [negMulLog_def]
    linarith [nn u, mul_le_mul_of_nonneg_left cost (p u).le]
  change _ + ((∑' u, f u) + 20000 * b) + 1 ≤ (sample m).H (record (505 * t)) +
    ((∑' u, f u) + 20000) + 1
  gcongr
  linarith

end StationaryWords.Quarter
