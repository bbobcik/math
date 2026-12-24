module

public import Collatz.StationaryReduction
public import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional entropy rates from finite blocks

A finite-block route to the stationary objective. For length n use
the conditional entropy of n gaps given n trits. The arguments work for
any nonnegative subadditive block statistic. Mixing two laws may change
a block statistic by a bounded amount, which disappears after division
by n. No conditioning on an infinite field occurs in this module.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- Conditions on a concrete block statistic. One unit
of boundary information may be replaced by any fixed mixture cost. -/
structure Blocks (F : Law → ℕ → ℝ) : Prop where
  /-- No block has negative information. -/
  nonneg : ∀ p ∈ domain, ∀ n, 0 ≤ F p n
  /-- Splitting a block gives an upper bound and hence a limiting rate. -/
  sub : ∀ p ∈ domain, Subadditive (F p)
  /-- The one-letter entropy controls the initial term. -/
  first : ∀ p ∈ domain, F p 1 ≤ entropy p
  /-- Only fixed lengths must be continuous along sequences of bounded mean. -/
  continuous : ∀ (A : ℝ) (f : ℕ → Law) (p : Law), (∀ n, Bounded A (f n)) →
    Tendsto f atTop (𝓝 p) → ∀ k, Tendsto (fun n => F (f n) k) atTop (𝓝 (F p k))
  /-- Mixing costs a bounded amount independent of length, which vanishes per letter. -/
  mix : ∀ x ∈ domain, ∀ y ∈ domain, ∀ z ∈ domain, ∀ t : ℝ, 0 < t → t < 1 →
    (∀ w, x w = t * y w + (1 - t) * z w) → ∃ C : ℝ, ∀ n,
      |F x n - (t * F y n + (1 - t) * F z n)| ≤ C

/-- The infimum excludes the empty word. -/
def rate (F : Law → ℕ → ℝ) (p : Law) :=
  sInf ((fun n : ℕ => F p n / n) '' Set.Ici 1)

namespace Blocks
variable {F : Law → ℕ → ℝ} (h : Blocks F)
include h

/-- Nonnegative block costs provide a common floor for the normalized costs. -/
theorem below {p : Law} (hp : p ∈ domain) :
    BddBelow (Set.range fun n : ℕ => F p n / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (h.nonneg p hp n) (Nat.cast_nonneg _)

/-- Subadditivity makes the infimum of normalized block costs their long-run limit. -/
theorem limit {p : Law} (hp : p ∈ domain) :
    Tendsto (fun n : ℕ => F p n / n) atTop (𝓝 (rate F p)) := by
  have t := (h.sub p hp).tendsto_lim (h.below hp)
  unfold Subadditive.lim at t
  exact t

/-- Any positive block length gives an upper estimate for the limiting rate. -/
theorem bound {p : Law} (hp : p ∈ domain) {k : ℕ} (hk : k ≠ 0) :
    rate F p ≤ F p k / k := by
  have t := (h.sub p hp).lim_le_div (h.below hp) hk
  unfold Subadditive.lim at t
  exact t

/-- The full source entropy bounds how much information the blocks can retain. -/
theorem cap (p : Law) (hp : p ∈ domain) : rate F p ≤ entropy p := by
  simpa using (h.bound hp (by decide : 1 ≠ (0 : ℕ))).trans
    (by simpa using h.first p hp : F p 1 / (↑(1 : ℕ) : ℝ) ≤ entropy p)

/-- A single finite depth approaching the infimum controls nearby laws. -/
theorem upper : Upper (rate F) := by
  intro A f x hf lim r hr
  obtain ⟨_, ⟨k, hk, rfl⟩, lt⟩ := exists_lt_of_csInf_lt
    (show ((fun n : ℕ => F x n / n) '' Set.Ici 1).Nonempty from
      ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩) hr
  filter_upwards [((h.continuous A f x hf lim k).div_const (k : ℝ)).eventually_lt_const lt]
    with n hn
  exact (h.bound (p := f n) ⟨A, hf n⟩ (Nat.ne_of_gt hk)).trans hn.le

/-- Both mixture errors disappear after normalization. -/
theorem affine : AffineOnLaws (rate F) := by
  intro x hx y hy z hz t a b mix
  obtain ⟨C, hC⟩ := h.mix x hx y hy z hz t a b mix
  have seq := ((h.limit hx).sub (((h.limit hy).const_mul t).add
    ((h.limit hz).const_mul (1 - t)))).abs
  have van : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto' seq van
  intro n
  simp only [← mul_div_assoc, ← add_div, ← sub_div, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact div_le_div_of_nonneg_right (hC n) (Nat.cast_nonneg _)

/-- If every finite collection of block constraints is approximately
realizable at a fixed mean bound, one limiting law realizes all of them.
The approximants may be periodic, with zero infinite entropy rate. -/
theorem simultaneous {A r : ℝ} (finite : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ p, Bounded A p ∧ ∀ k ≤ N, r * k - ε ≤ F p k) :
    ∃ x ∈ domain, mean x ≤ A ∧ r ≤ rate F x := by
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ep (n : ℕ) : 0 < e n := one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have zero : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose p hp hi using fun n => finite n (e n) (ep n)
  -- Take one subsequence before fixing a block length. All lengths need the same law.
  obtain ⟨x, hx, φ, inc, lim⟩ := (compact A).tendsto_subseq (x := p) hp
  have xd : x ∈ domain := ⟨A, hx⟩
  refine ⟨x, xd, Real.tsum_le_of_sum_le (moment_nonneg xd) hx.2.2, ?_⟩
  unfold rate
  refine le_csInf ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  have pos : 0 < k := hk
  apply (le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr
  have along := inc.tendsto_atTop
  have lower := (tendsto_const_nhds (x := r * (k : ℝ))).sub (zero.comp along)
  rw [sub_zero] at lower
  apply le_of_tendsto_of_tendsto lower (h.continuous A _ x (fun i => hp (φ i)) lim k)
  filter_upwards [along.eventually (eventually_ge_atTop k)] with i hi'
  exact hi (φ i) k hi'

end Blocks
end StationaryWords

namespace Collatz.InverseTree
open StationaryWords Filter Real

/-- Finite version of the empirical estimate. For fixed N and error ε
it suffices to realize those N block inequalities on every sufficiently
large family, with no control over longer blocks. -/
def FiniteTransfer (F : Law → ℕ → ℝ) : Prop :=
  ∀ b j : ℕ, 0 < j → j ≤ b → ∀ r : ℝ, ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ z : Root, exp (r * j * n) < (count (b * n) (j * n) z : ℝ) →
      ∃ p, Bounded ((b : ℝ) / j) p ∧ ∀ k ≤ N, r * k - ε ≤ F p k

/-- Pass a transfer estimate for finite blocks to families at the limiting rate. -/
theorem retains_of_finite {F : Law → ℕ → ℝ} (h : Blocks F) (finite : FiniteTransfer F) :
    RetainsFamilies (rate F) := by
  intro b j hj hjb r often
  apply h.simultaneous
  intro N ε he
  obtain ⟨n, ⟨z, hz⟩, ok⟩ := (often.and_eventually (finite b j hj hjb r N ε he)).exists
  exact ok z hz

/-- The remaining inputs to this route concern finite blocks, the
stationary entropy bound for extreme laws, and the separate minimum. -/
theorem conjectureC_of_blocks {F : Law → ℕ → ℝ} (h : Blocks F) (finite : FiniteTransfer F)
    (extreme : ExtremeBound (rate F)) (lo : LowerBlocks) : ConjectureC :=
  conjectureC_of_stationary h.cap h.upper h.affine (retains_of_finite h finite) extreme lo

end Collatz.InverseTree
