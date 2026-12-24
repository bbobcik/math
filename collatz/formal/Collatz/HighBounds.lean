module

public import Collatz.SideCosts
import Mathlib.Tactic.Linarith

/-!
# Entropy bounds for the high digits

Initial and final entropy bounds for the addition experiment.
The background is the initial residue and total time. The only losses
come from that time, extra trits, and the over-budget backup.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.High
open TritStream Information ObservedEntropy
open scoped Classical

variable {p : Law} (hp : p ∈ domain) (m n : ℕ)

/-- Entropy of the first m trits, in nats. -/
def trits (p : Law) (m : ℕ) := FiniteEntropy.H (digitLaw p m)

/-- The scaled high digits can be reconstructed from the full
residue and the prefix cost. -/
theorem scaled_bound :
    (paired hp m n).H (side data scaled n) ≤ trits p (n + m) + clockEntropy p m := by
  let s := paired hp m n
  have t : s.H (fun x => time x.1) = clockEntropy p m := by
    rw [← (s.output _).tsum_eq, s.first_dist (rows hp m n) time]
    rfl
  rw [← t]
  unfold trits
  rw [← full_entropy hp m n]
  apply s.pair_le (fullLabel m n) (fun x => time x.1)
  intro x y e f
  have d : data x = data y := Prod.ext ((decodes m n).1 x y e) f
  exact Prod.ext d ((scaled_iff d).mpr e)

/-- Neither the translation nor the background requires any suffix
gaps. The background contains the initial trits. -/
theorem prefix_bounds :
    (paired hp m n).H (side data shift n) ≤ Word.joint p m ∧
    trits p m ≤ (paired hp m n).H data := by
  constructor
  · rw [← front_entropy hp m n]
    apply Sample.mono
    intro x y h
    simp [side, shift, data, h]
  have t := (margins hp m n).1.trits
  unfold trits
  rw [← t, ← Sample.finite_label]
  exact Sample.mono _ (fun _ _ h => (Prod.mk.inj h).1)

/-- The output is a suffix residue and hence has the stationary law. -/
theorem output_bound :
    output (paired hp m n) data (scaled + shift) n ≤ trits p n := by
  have t := (margins hp m n).2.trits
  unfold trits output
  rw [← t, ← Sample.finite_label, sub_le_iff_le_add,
      add_comm ((paired hp m n).H (fun x => digits n x.2))]
  apply Sample.pair_le
  intro x y d h
  have eq := (sum_digits x).trans (h.trans (sum_digits y).symm)
  exact Prod.ext d ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq)

/-- The backup and the full history recover both the prefix and
the entire original label. The backup is blank on affordable words. -/
theorem history_bound {a : ℝ} (fit : a * m ≤ n) :
    residual p m + trits p (n + m) - extra hp m n ≤
      (paired hp m n).H (hist data scaled shift n) + (tailCost p a m + 1) := by
  unfold extra trits
  rw [sub_sub_cancel]
  apply le_trans _ (add_le_add_right (backup_cost hp a m n) _)
  apply Sample.pair_le
  intro x y h e
  obtain ⟨d, r⟩ := Prod.mk.inj h
  obtain ⟨u, w⟩ := Prod.mk.inj r
  refine Prod.ext ?_ ((scaled_iff d).mp u)
  by_cases high : a * m < Word.ticks m x.1
  · change backup a x.1 = backup a y.1 at e
    unfold backup at e
    rw [ite_eq_left high] at e
    split at e
    · exact Option.some.inj e
    contradiction
  apply recover d w
  have le := (le_of_not_gt high).trans fit
  rw [← time_cast] at le
  exact_mod_cast le

/-- At the final precision the account is controlled by sublinear
errors, while the choices retain the residual rate. -/
theorem endpoints {a : ℝ} (fit : a * m ≤ n) :
    residual p m - extra hp m n - (tailCost p a m + 1) - clockEntropy p m ≤
      choices data scaled shift (paired hp m n) n ∧
    account data scaled shift (paired hp m n) n ≤
      trits p m + trits p n - trits p (n + m) + clockEntropy p m +
        2 * (extra hp m n + (tailCost p a m + 1)) := by
  have h := history_bound hp m n fit
  have t := scaled_bound hp m n
  obtain ⟨u, v⟩ := prefix_bounds hp m n
  have z := output_bound hp m n
  unfold output at z
  unfold choices account
  -- Subtracting the observed digits leaves precisely the conditional block entropy.
  have eq : residual p m = Word.joint p m - trits p m := rfl
  constructor <;> linarith

end StationaryWords.High
