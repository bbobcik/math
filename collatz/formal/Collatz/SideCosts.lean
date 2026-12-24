module

public import Collatz.ShiftedWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cost of recording auxiliary information

Side information in the high-trit argument. A single time total
of linear mean costs sublinear entropy. Recording the whole prefix
only on the high-cost tail also costs sublinear entropy.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.High
open Information ObservedEntropy Real Filter Topology
open scoped Classical
variable {p : Law} {m n : ℕ}

/-- The distribution of any tick total, computed on the prefix alone. -/
def clockLaw (p : Law) (m : ℕ) := dist time (fun u => p (Word.list m u))

/-- Entropy in the random elapsed tick count of an m-gap word. -/
def clockEntropy (p : Law) (m : ℕ) := ∑' i, negMulLog (clockLaw p m i)

/-- Grouping words by their elapsed time preserves normalization. -/
theorem clock_mass (hp : p ∈ domain) (m : ℕ) : HasSum (clockLaw p m) 1 :=
  (paired hp m 0).weights (fun x => time x.1) |>.congr_fun fun i => by
    unfold Sample.weight clockLaw
    rw [(paired hp m 0).first_dist (rows hp m 0) time]

/-- Stationarity makes expected elapsed time equal to m times the mean gap cost. -/
theorem clock_mean (hp : p ∈ domain) (m : ℕ) :
    HasSum (fun i => clockLaw p m i * i) (m * mean p) := by
  let f (z : ℕ × Word m) := (if time z.2 = z.1 then p (Word.list m z.2) else 0) * (z.1 : ℝ)
  have joint : HasSum f (m * mean p) := by
    apply sum_cols _ _ (Word.total_cost hp m)
    · intro z; exact mul_nonneg (by split <;> simp [((stationary hp).2.1 _).1]) (Nat.cast_nonneg _)
    intro u
    apply (hasSum_ite_eq' (time u) (p (Word.list m u) * Word.ticks m u)).congr_fun
    intro i
    by_cases h : time u = i
    · subst i; simp [f, time_cast]
    simp [f, h]
  exact joint.prod_fiberwise fun i => (fiber time (Word.total (stationary hp) m).summable
      i).mul_right _

/-- Use a fixed geometric reference with arbitrarily small log slope.
Its fixed normalization cost disappears after division by length. -/
theorem clock_limit (hp : p ∈ domain) :
    Tendsto (fun m : ℕ => clockEntropy p m / m) atTop (𝓝 0) := by
  have pos (m i : ℕ) : 0 ≤ clockLaw p m i :=
    (probability time (Word.total (stationary hp) m) (fun _ => ((stationary hp).2.1 _).1) i).1
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pm : 0 < mean p := zero_lt_one.trans_le (mean_ge hp)
  -- Spend half the tolerance on the mean and dilute the fixed cost over the block.
  let d := (ε / 2) / mean p
  have hd : 0 < d := by unfold d; positivity
  have eq : d * mean p = ε / 2 := div_mul_cancel₀ _ pm.ne'
  have r := exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  let c := 1 / (1 - exp (-d))
  have small : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [small.eventually_lt_const (half_pos he), eventually_gt_atTop 0] with m hm h
  have t := (GapEntropy.geometricComparison (pos m) le_rfl (clock_mass hp m)
    (clock_mean hp m) (exp_pos _) r (show (0 : ℝ) < 1 from one_pos)).2
  rw [log_exp, log_one] at t
  have low : 0 ≤ clockEntropy p m := tsum_nonneg fun i =>
    negMulLog_nonneg (pos m i) (le_hasSum (clock_mass hp m) i (fun j _ => pos m j))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg low (Nat.cast_nonneg _))]
  have pm' : 0 < (m : ℝ) := Nat.cast_pos.mpr h
  apply (div_lt_iff₀ pm').mpr
  unfold clockEntropy
  have a := (div_lt_iff₀ pm').mp hm
  unfold c at a
  linarith [congrArg (fun x : ℝ => x * m) eq]

/-- Save the original tuple only on the part above the budget. -/
def backup (a : ℝ) (u : Word m) : Option (Word m) :=
  if a * m < Word.ticks m u then some u else none

/-- Count only entropy contributions from words spending more than a ticks per gap on
average. -/
def tailCost (p : Law) (a : ℝ) (m : ℕ) :=
  ∑' u, if a * m < Word.ticks m u then negMulLog (p (Word.list m u)) else 0

/-- A common symbol for all affordable words costs at most one nat.
The remaining atoms have exactly their original masses. -/
theorem backup_cost (hp : p ∈ domain) (a : ℝ) (m n : ℕ) :
    (paired hp m n).H (fun x => backup a x.1) ≤ tailCost p a m + 1 := by
  let s := paired hp m n
  let b := fun x : Word m × Word n => backup a x.1
  let q := dist b s.p
  have cap : negMulLog (q none) ≤ 1 := by
    have pos : 0 ≤ q none := (probability b s.total s.pos _).1
    by_cases e : q none = 1
    · simp [e]
    have l := FiniteEntropy.strict_loss pos one_pos e
    unfold FiniteEntropy.loss at l
    rw [log_one] at l
    linarith
  -- Only over-budget words need individual symbols in the auxiliary observation.
  have atom (u : Word m) : q (some u) =
      if a * m < Word.ticks m u then p (Word.list m u) else 0 := by
    unfold q b
    rw [s.first_dist (rows hp m n) (backup a)]
    unfold ObservedEntropy.dist
    rw [tsum_eq_single u]
    · unfold backup
      split <;> simp
    intro v ne
    unfold backup
    split <;> simp [ne]
  have sub := (s.output b).sub (hasSum_ite_eq none (negMulLog (q none)))
  have vanish : ∀ x ∉ Set.range (@some (Word m)),
      negMulLog (q x) - (if x = none then negMulLog (q none) else 0) = 0 := by
    rintro (_ | u) h
    · simp
    exact (h ⟨u, rfl⟩).elim
  have t := ((Option.some_injective _).hasSum_iff vanish).mpr sub
  have eq : tailCost p a m = s.H b - negMulLog (q none) := by
    apply HasSum.tsum_eq
    apply t.congr_fun
    intro u
    simp only [Function.comp_apply, atom]
    split <;> simp
  change s.H b ≤ _
  linarith

end StationaryWords.High
