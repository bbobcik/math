module

public import Collatz.LegalWords
public import Collatz.TypicalClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding the frequency of small menus

Few labels have small legal menus under a smoothed geometric law.
Count typical prefixes only once, summing over the extra gap used
to witness the terminal unit condition.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open High Real Finset Filter Topology Collatz.InverseTree
open scoped Classical

/-- A union of small menus, one for each possible label. -/
theorem cover (k m : ℕ) {D : ℝ} (hd : 0 < D) :
    ∃ s : Finset (Word m), (s.card : ℝ) ≤ (3 : ℝ) ^ (1 + m) * D ∧
    ∀ x : Word m × Word 1, Word.ticks m x.1 ≤ k →
      (gaps k m (fullLabel m 1 x).val : ℝ) < D → x.1 ∈ s := by
  have each (z : ZMod (3 ^ (1 + m))) : ∃ s : Finset (Word m), (s.card : ℝ) ≤ D ∧
      ∀ u, Word.ticks m u ≤ k → (gaps k m z.val : ℝ) < D → Allowed z.val u → u ∈ s := by
    by_cases h : z.val % 3 ≠ 0 ∧ (gaps k m z.val : ℝ) < D
    · obtain ⟨s, c, e⟩ := menu_exists k m z.val h.1
      exact ⟨s, by rw [c]; exact h.2.le, fun u t _ a => (e u).mpr ⟨t, a⟩⟩
    exact ⟨∅, by simpa using hd.le, fun _ _ b a => (h ⟨allowed_unit a, b⟩).elim⟩
  choose s cap ok using each
  refine ⟨univ.biUnion s, ?_, ?_⟩
  · have t := sum_le_sum (s := univ) (fun z _ => cap z)
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at t
    refine le_trans ?_ t
    exact_mod_cast card_biUnion_le
  intro x cost small
  exact mem_biUnion.mpr ⟨fullLabel m 1 x, mem_univ _, ok _ x.1 cost small
    ⟨x.2, ZMod.natCast_zmod_val _⟩⟩

end StationaryWords.Quarter

namespace StationaryWords
open High Real Finset Filter Topology Collatz.InverseTree
open Quarter (value cover)
open scoped Classical

/-- A smoothed source with mean a and entropy log 3 + b in nats per gap.
One trit per gap pays for specifying the root. The remaining rate b
will pay for distinct paths. The slope bounds control clock deviations. -/
structure MenuScale where
  /-- Independent source used to estimate typical word counts. -/
  G : GeometricSource
  /-- Mean number of ticks per gap. -/
  a : ℝ
  /-- Information per gap in excess of one ternary digit. -/
  b : ℝ
  /-- Identify the time scale with the source mean. -/
  clock_eq : mean G.law = a
  /-- Subtracting the cost of the root digits leaves the target rate. -/
  price_eq : G.price G.law = log 3 + b
  /-- Bounds the effect of an error in the total time. -/
  slope : G.slope ∈ Set.Icc (0 : ℝ) 1
  /-- Summability controls the accumulated error above a fixed prefix. -/
  smooth : Summable G.noise

namespace MenuScale
variable (S : MenuScale)

/-- A typical prefix is unlikely enough to count words by their mass. -/
theorem atom {ρ : ℝ} (hr : 0 < ρ) (m : ℕ) (u : Word m)
    (lo : (S.a - ρ) * m ≤ Word.ticks m u) :
    S.G.law (Word.list m u) ≤ exp (-(log 3 + S.b - ρ) * m) := by
  rw [← log_le_iff_le_exp (S.G.positive _)]
  have price := S.price_eq
  rw [GeometricSource.price, S.clock_eq] at price
  linarith [S.G.surprise m u, congrArg (fun x : ℝ => x * m) price,
    mul_le_mul_of_nonneg_right lo S.slope.1,
    mul_le_mul_of_nonneg_left S.slope.2 (mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) m))]

/-- Sum over the witness gap without changing prefix probabilities. -/
theorem prefix_sum {m : ℕ} (a : Word m → Prop) [DecidablePred a] :
    HasSum (fun x : Word m × Word 1 =>
      if a x.1 then (paired S.G.member m 1).p x else 0)
      (∑' u, if a u then S.G.law (Word.list m u) else 0) := by
  apply sum_rows (g := fun u => if a u then S.G.law (Word.list m u) else 0)
  · intro x; split <;> simp [Information.Sample.pos]
  · intro u
    by_cases h : a u
    · simpa only [h, ↓reduceIte] using rows S.G.member m 1 u
    simp [h]
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (by intro u; split <;> simp [(S.G.positive _).le])
    (by intro u; split <;> [exact le_rfl;exact (S.G.sample m).pos u]) (S.G.sample m).total.summable

/-- Threshold and upper clock for the given source. -/
def threshold (ρ : ℝ) (m : ℕ) := exp ((S.b - 2 * ρ) * m)

/-- Round the slightly enlarged budget per gap up to whole ticks. -/
def clock (ρ : ℝ) (m : ℕ) := ⌈(S.a + ρ) * m⌉₊

/-- A residue is scarce when too few m-gap words fit inside that budget. -/
def scarce (ρ : ℝ) (m z : ℕ) := (gaps (S.clock ρ m) m z : ℝ) < S.threshold ρ m

/-- The factor three pays for retaining one extra trit. -/
theorem union_price (ρ : ℝ) (m : ℕ) :
    (3 : ℝ) ^ (1 + m) * S.threshold ρ m * exp (-(log 3 + S.b - ρ) * m) =
      3 * exp (-(ρ * m)) := by
  rw [pow_add, pow_one, ← exp_log (by norm_num : (0 : ℝ) < 3), ← exp_natCast_mul,
    exp_log (by norm_num : (0 : ℝ) < 3), mul_assoc, mul_assoc]
  unfold threshold
  rw [← exp_add, ← exp_add]
  congr 2
  ring

/-- Probability of a scarce label is bounded by the two clock tails
and a term that decays exponentially with the prefix length. -/
theorem scarce_bound {ρ : ℝ} (hr : 0 < ρ) (m : ℕ) :
    ∃ v, HasSum (fun u : Word (1 + m) =>
      S.G.law (Word.list (1 + m) u) * (if S.scarce ρ m (value u) then 1 else 0)) v ∧
      v ≤ (∑' u, if Word.ticks m u ∈ Set.Icc ((S.a - ρ) * m) ((S.a + ρ) * m)
        then 0 else S.G.law (Word.list m u)) + 3 * exp (-(ρ * m)) := by
  obtain ⟨s, cap, ok⟩ := cover (S.clock ρ m) m (show 0 < S.threshold ρ m from exp_pos _)
  let a (u : Word m) := Word.ticks m u ∈ Set.Icc ((S.a - ρ) * m) ((S.a + ρ) * m)
  let r := s.filter a
  let b (u : Word m) := u ∈ r
  have small : (∑' u, if b u then S.G.law (Word.list m u) else 0) ≤ 3 * exp (-(ρ * m)) := by
    rw [tsum_eq_sum (s := r) (by intro u hu; simp [b, hu]), ← S.union_price]
    have h : (r.card : ℝ) ≤ (3 : ℝ) ^ (1 + m) * S.threshold ρ m :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans cap
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u hu
    rw [ite_eq_left (show b u from hu)]
    exact S.atom hr m u (mem_filter.mp hu).2.1
  let bad (u : Word (1 + m)) := S.scarce ρ m (value u)
  have event := ((S.G.sample (1 + m)).total.summable.indicator {u | bad u}).hasSum
  refine ⟨_, event.congr_fun (by intro u; simp [Set.indicator, bad, GeometricSource.sample,
      mul_ite]), ?_⟩
  -- Separate failures of the time bound before estimating the size of each menu.
  have first := S.prefix_sum (fun u => ¬a u)
  simp only [ite_not] at first
  refine le_trans ?_ (add_le_add_right small _)
  apply hasSum_le _ ((Word.join m 1).hasSum_iff.mpr event) (first.add (S.prefix_sum b))
  intro x
  have pos := (paired S.G.member m 1).pos x
  change (if S.scarce ρ m (fullLabel m 1 x).val then (paired S.G.member m 1).p x else 0) ≤ _
  by_cases t : a x.1
  · rw [ite_eq_left t, zero_add]
    split
    · rename_i h
      rw [ite_eq_left (show b x.1 from mem_filter.mpr
        ⟨ok x (t.2.trans (Nat.le_ceil _)) h, t⟩)]
    split <;> simp [pos]
  rw [ite_eq_right t]
  split_ifs <;> linarith

/-- Under independent geometric sampling, the probability of scarcity tends to zero. -/
theorem scarce_rare {ρ δ : ℝ} (hr : 0 < ρ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ v, HasSum (fun u : Word (1 + m) =>
      S.G.law (Word.list (1 + m) u) * (if S.scarce ρ m (value u) then 1 else 0)) v ∧ v < δ := by
  have clockTail := clock_concentration S.G.member S.G.extreme
    (show S.a - ρ < mean S.G.law by rw [S.clock_eq]; linarith)
    (show mean S.G.law < S.a + ρ by rw [S.clock_eq]; linarith)
  have tail : Tendsto (fun m : ℕ => 3 * exp (-(ρ * m))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hr))).const_mul 3
  -- Both errors must be small at the same block length.
  have lim := clockTail.add tail
  rw [add_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds hd)] with m h
  obtain ⟨v, t, b⟩ := S.scarce_bound hr m
  exact ⟨v, t, b.trans_lt h⟩

/-- At fixed low precision, a single unit class has good menus
on almost all of its uniform lifts for each sufficiently large length. -/
theorem abundant_lifts {ρ ε : ℝ} (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∃ z : ℕ, z < 3 ^ l ∧ z % 3 ≠ 0 ∧
      (∑ y : ZMod (3 ^ (1 + n)), if S.scarce ρ (n + l) (z + 3 ^ l * y.val) then (1 : ℝ) else 0) /
        (3 : ℝ) ^ (1 + n) < ε := by
  filter_upwards [S.G.rare_lifts S.smooth he] with l h
  have lim : Tendsto (fun n : ℕ => n + l) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n l) tendsto_id
  filter_upwards [lim.eventually (S.scarce_rare hr (show 0 < ε / 4 by positivity))] with n small
  obtain ⟨v, t, b⟩ := small
  apply h (1 + n) (S.scarce ρ (n + l)) v _ b
  have eq : ∀ k : ℕ, k = 1 + (n + l) → HasSum (fun u : Word k =>
      S.G.law (Word.list k u) * (if S.scarce ρ (n + l) (value u) then 1 else 0)) v := by
    rintro k rfl
    exact t
  exact eq _ (Nat.add_assoc ..)

end MenuScale

namespace Quarter

/-- At mean four the information left after specifying a trit equals
four times the logarithmic tree growth rate. -/
def scale : MenuScale where
  G := source
  a := 4
  b := 4 * log (4 / 3)
  clock_eq := mean_four
  price_eq := by
    change log 3 + mean law * log (4 / 3) = _
    rw [mean_four]
  slope := by
    change log (4 / 3) ∈ Set.Icc (0 : ℝ) 1
    exact ⟨log_nonneg (by norm_num), by
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]⟩
  smooth := noise_sum

/-- A typical prefix must pay the indicated information cost. -/
theorem atom {ρ : ℝ} (hr : 0 < ρ) (m : ℕ) (u : Word m)
    (lo : (4 - ρ) * m ≤ Word.ticks m u) :
    law (Word.list m u) ≤ exp (-(GapEntropy.geometric 4 - ρ) * m) :=
  by
    rw [show GapEntropy.geometric 4 = log 3 + 4 * log (4 / 3) by linarith [GapEntropy.atFour]]
    exact scale.atom hr m u lo

/-- Sum over the witness gap without changing prefix probabilities. -/
theorem prefix_sum {m : ℕ} (a : Word m → Prop) [DecidablePred a] :
    HasSum (fun x : Word m × Word 1 =>
      if a x.1 then (paired member m 1).p x else 0)
      (∑' u, if a u then law (Word.list m u) else 0) :=
  scale.prefix_sum a

/-- Threshold and upper clock for the mean-four argument. -/
def threshold (ρ : ℝ) (m : ℕ) := exp ((4 * log (4 / 3) - 2 * ρ) * m)

/-- Round the slightly enlarged budget of four ticks per gap up to whole ticks. -/
def clock (ρ : ℝ) (m : ℕ) := ⌈(4 + ρ) * m⌉₊

/-- A residue is scarce when too few m-gap words fit inside that budget. -/
def scarce (ρ : ℝ) (m z : ℕ) := (gaps (clock ρ m) m z : ℝ) < threshold ρ m

/-- The factor three pays for retaining one extra trit. -/
theorem union_price (ρ : ℝ) (m : ℕ) :
    (3 : ℝ) ^ (1 + m) * threshold ρ m * exp (-(GapEntropy.geometric 4 - ρ) * m) =
      3 * exp (-(ρ * m)) :=
  by
    rw [show GapEntropy.geometric 4 = log 3 + 4 * log (4 / 3) by linarith [GapEntropy.atFour]]
    exact scale.union_price ρ m

/-- Probability of a scarce label is bounded by the two clock tails
and a term that decays exponentially with the prefix length. -/
theorem scarce_bound {ρ : ℝ} (hr : 0 < ρ) (m : ℕ) :
    ∃ v, HasSum (fun u : Word (1 + m) =>
      law (Word.list (1 + m) u) * (if scarce ρ m (value u) then 1 else 0)) v ∧
      v ≤ (∑' u, if Word.ticks m u ∈ Set.Icc ((4 - ρ) * m) ((4 + ρ) * m)
        then 0 else law (Word.list m u)) + 3 * exp (-(ρ * m)) :=
  scale.scarce_bound hr m

/-- Under independent geometric sampling, the probability of scarcity tends to zero. -/
theorem scarce_rare {ρ δ : ℝ} (hr : 0 < ρ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ v, HasSum (fun u : Word (1 + m) =>
      law (Word.list (1 + m) u) * (if scarce ρ m (value u) then 1 else 0)) v ∧ v < δ :=
  scale.scarce_rare hr hd

/-- At fixed low precision, a single unit class has good menus
on almost all of its uniform lifts for each sufficiently large length. -/
theorem abundant_lifts {ρ ε : ℝ} (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∃ z : ℕ, z < 3 ^ l ∧ z % 3 ≠ 0 ∧
      (∑ y : ZMod (3 ^ (1 + n)), if scarce ρ (n + l) (z + 3 ^ l * y.val) then (1 : ℝ) else 0) /
        (3 : ℝ) ^ (1 + n) < ε :=
  scale.abundant_lifts hr he

end Quarter
end StationaryWords
