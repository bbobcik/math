module

public import Collatz.PathCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructing a rule with many legal choices

Build the random rule from the typical count. Every available
list at the chosen budget is used. At exceptional residues the larger
fallback budget supplies at least two legal lists.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Quarter High Finset Filter Real

/-- Exceptional when the smaller budget supplies fewer than D lists. -/
def bad (m k : ℕ) (D : ℝ) (x : Root) : ℝ := if (count k m x : ℝ) < D then 1 else 0

/-- The first m+1 ternary digits suffice to decide whether the menu is too small. -/
theorem bad_local (m k : ℕ) (D : ℝ) : Local m (bad m k D) := by
  intro x y e
  simp only [bad, count, gaps_congr e]; rfl

/-- Translate the bound on poor residues into a fraction of exceptional lifts above each
root. -/
theorem bad_lifts {m k l n : ℕ} (size : m = l + n) {D ε : ℝ}
    (h : ∀ x : ℕ, x % 3 ≠ 0 → poor m k (l + 1) n x D < ε) (x : Root) :
    lifts m x (bad m k D) ≤ (3 : ℝ) ^ m * ε := by
  subst m
  rw [split_lifts, pow_add, mul_assoc]
  have e : (3 : ℝ) ^ l * ((3 : ℝ) ^ n * ε) = ∑ _ : ZMod (3 ^ l), (3 : ℝ) ^ n * ε := by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [e]
  apply sum_le_sum
  intro i _
  have t := (div_lt_iff₀ (by positivity : 0 < (3 : ℝ) ^ n)).mp
    (h _ (raiseUnit x i.val).property)
  rw [mul_comm ε] at t
  simpa only [bad, count, raiseUnit, pow_succ' 3 l, mul_assoc] using! t.le

/-- Allowing six ticks per gap guarantees at least two choices even at a poor root. -/
theorem fallback (m : ℕ) (hm : 0 < m) (x : Root) : 2 ≤ count (6 * m) m x := by
  have two : ∀ y < 3 ^ (1 + 1), y % 3 ≠ 0 → 2 ≤ gaps 6 1 y := by decide +kernel
  have a := repeatLower two m x.val x.property
  rw [one_mul] at a
  exact (show 2 ≤ (2 : ℕ) ^ m from le_self_pow₀ (by decide) hm.ne').trans a

/-- Legality including the last unit condition is local. -/
theorem allowed_congr {m x y : ℕ} (e : x ≡ y [MOD 3 ^ (m + 1)]) (w : Word m) :
    Allowed x w ↔ Allowed y w := by
  have eq : (x : ZMod (3 ^ (1 + m))) = y :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (by rwa [Nat.add_comm])
  unfold Allowed
  rw [eq]

/-- Use the cheap menu wherever it meets the target size and the guaranteed menu elsewhere.
-/
theorem rule_exists {m k : ℕ} (hm : 0 < m) (hk : k ≤ 6 * m) {D : ℝ} (hd : 2 ≤ D) :
    ∃ R : Rule m (6 * m), R.Offers (bad m k D) k D := by
  classical
  let price (x : Root) := if (count k m x : ℝ) < D then 6 * m else k
  choose s card ok using fun x : Root => menu_exists (price x) m x.val x.property
  have low (x) : 2 ≤ (s x).card := by
    rw [card]
    unfold price
    split
    · exact fallback m hm x
    rename_i h
    exact_mod_cast (hd.trans (le_of_not_gt h))
  have fit (x) (w) (h : w ∈ s x) : time w ≤ price x := by
    have e := ((ok x w).mp h).1
    rw [← time_cast] at e
    exact_mod_cast e
  -- The rule must be implementable from the visible digits alone.
  have same (x y : Root) (e : x.val ≡ y.val [MOD 3 ^ (m + 1)]) : s x = s y := by
    have a : price x = price y := by simp only [price, count, gaps_congr e]; rfl
    ext w
    rw [ok, ok, a, allowed_congr e]
  let R : Rule m (6 * m) := ⟨hm, s, low, fun x w h => ((ok x w).mp h).2,
    fun x w h => (fit x w h).trans (by unfold price; split <;> omega), same⟩
  refine ⟨R, fun x => ?_⟩
  by_cases e : (count k m x : ℝ) < D
  · exact Or.inr (by simp [bad, e])
  have p : price x = k := ite_eq_right e
  exact Or.inl ⟨by simp [bad, e], show D ≤ ((s x).card : ℝ) by
    rw [card, p]; exact le_of_not_gt e, fun w h => (fit x w h).trans_eq p⟩

/-- Choose the low precision first and then take a sufficiently long
block so both the fixed doubling cost and clock rounding are absorbed. -/
theorem plentifulAt (S : MenuScale) (ha : S.a ≤ 4) {ρ ε : ℝ} (hr : 0 < ρ) (small : 4 * ρ ≤ S.b)
    (rate : ρ ≤ 1) (he : 0 < ε) :
    ∃ m k : ℕ, ∃ R : Rule m (6 * m), (k : ℝ) ≤ (S.a + 2 * ρ) * m ∧
      R.Offers (bad m k (S.threshold ρ m)) k (S.threshold ρ m) ∧
      (∀ x, lifts m x (bad m k (S.threshold ρ m)) ≤ (3 : ℝ) ^ m * ε) ∧ 2 ≤ S.threshold ρ m := by
  obtain ⟨l, h, hl⟩ := ((abundantAt S hr he).and (eventually_gt_atTop 0)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have lim : Tendsto (fun n : ℕ => ρ * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hr
  obtain ⟨n, ok, big⟩ := (h.and (lim.eventually (eventually_ge_atTop
    ((1 : ℝ) + ↑(2 * 3 ^ (j + 1) : ℕ))))).exists
  -- Keep the initial precision fixed so the cost of changing roots stays bounded.
  let m := n + (j + 1)
  let k := S.clock ρ m + 2 * 3 ^ (j + 1)
  have hm : 0 < m := by unfold m; omega
  have room : 1 + ↑(2 * 3 ^ (j + 1) : ℕ) ≤ ρ * m := big.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_add_right ..)) hr.le)
  have cost : (k : ℝ) ≤ (S.a + 2 * ρ) * m := by
    have ap : 0 < S.a := S.clock_eq ▸ zero_lt_one.trans_le (mean_ge S.G.member)
    unfold k MenuScale.clock
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (S.a + ρ) * (m : ℝ))]

  have fit : k ≤ 6 * m := by
    have le := cost.trans (mul_le_mul_of_nonneg_right (by linarith : S.a + 2 * ρ ≤ 6)
      (Nat.cast_nonneg _))
    exact_mod_cast le
  have two : 2 ≤ S.threshold ρ m := by
    unfold MenuScale.threshold
    rw [← log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) (2 * 3 ^ (j + 1)), log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨R, r⟩ := rule_exists hm fit two
  exact ⟨m, k, R, cost, r, bad_lifts (l := j) (n := 1 + n) (by unfold m; omega) ok, two⟩

/-- Choose the low precision first and then take a sufficiently long
block so both the fixed doubling cost and clock rounding are absorbed. -/
theorem plentiful {ρ ε : ℝ} (hr : 0 < ρ) (small : ρ ≤ log (4 / 3)) (he : 0 < ε) :
    ∃ m k : ℕ, ∃ R : Rule m (6 * m), (k : ℝ) ≤ (4 + 2 * ρ) * m ∧
      R.Offers (bad m k (threshold ρ m)) k (threshold ρ m) ∧
      (∀ x, lifts m x (bad m k (threshold ρ m)) ≤ (3 : ℝ) ^ m * ε) ∧ 2 ≤ threshold ρ m :=
  plentifulAt scale le_rfl hr (by change 4 * ρ ≤ 4 * log (4 / 3); linarith)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]) he

end Collatz.InverseTree
