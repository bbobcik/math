module

public import Collatz.ConditionalSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The cost of sequential prediction

A finite sequential prediction bound. On a uniform set of histories,
revealing the next block refines the partition by the known prefix.
A predictor that assigns total mass at most one to the possible blocks
pays at least the average logarithmic drop in prefix class size.
-/

@[expose] public section
noncomputable section
namespace PrefixCost
open Real Finset

variable {X A B D : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]

/-- Class of histories indistinguishable after observing a. -/
def cell (a : X → A) (x : X) := univ.filter (fun y => a y = a x)

/-- Logarithmic size in nats. Every class here contains its own witness. -/
def remaining (a : X → A) (x : X) := log (cell a x).card

/-- The current point belongs to its own cell, so its cardinality can be logged. -/
theorem positive (a : X → A) (x : X) : 0 < ((cell a x).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x, by simp [cell]⟩)

/-- One over the class size distributes one unit uniformly over a class. -/
theorem normalize (a : X → A) (x : X) :
    ∑ y ∈ cell a x, (1 : ℝ) / (cell a y).card = 1 := by
  have eq (y : X) (hy : y ∈ cell a x) : cell a y = cell a x := by
    unfold cell
    rw [(mem_filter.mp hy).2]
  rw [sum_congr rfl (fun y hy => congrArg (fun s : Finset X => (1 : ℝ) / s.card) (eq y hy)),
    sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ (positive a x).ne']

/-- The expected ratio of predicted probability to actual conditional
probability is at most one. Reindex by the conditioning history. -/
theorem ratios (a : X → A) (b : X → B) (q : X → ℝ)
    (budget : ∀ x, ∑ y ∈ cell a x, q y / (cell b y).card ≤ 1) :
    ∑ y, (cell a y).card * (q y / (cell b y).card) ≤ ∑ _ : X, (1 : ℝ) := by
  apply le_trans _ (sum_le_sum (s := univ) (fun x _ => budget x))
  simp only [cell, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp [eq_comm]

/-- An information inequality with no probabilistic infrastructure.
The history-specific predictions must be positive on realized blocks. -/
theorem predicted (a : X → A) (b : X → B) (q : X → ℝ) (pos : ∀ x, 0 < q x)
    (budget : ∀ x, ∑ y ∈ cell a x, q y / (cell b y).card ≤ 1) :
    ∑ x, remaining a x - ∑ x, remaining b x ≤ ∑ x, -log (q x) := by
  have term (x : X) : remaining a x - remaining b x + log (q x) ≤
      (cell a x).card * (q x / (cell b x).card) - 1 := by
    have l := log_le_sub_one_of_pos (mul_pos (positive a x) (div_pos (pos x) (positive b x)))
    rw [log_mul (positive a x).ne' (div_pos (pos x) (positive b x)).ne',
        log_div (pos x).ne' (positive b x).ne'] at l
    unfold remaining
    linarith
  have t := sum_le_sum (s := univ) (fun x _ => term x)
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib] at t
  rw [sum_neg_distrib]
  linarith [ratios a b q budget]

/-- For a fixed old prefix, each new block gives a single refined class.
If its label is already determined, conditional prediction is affordable. -/
theorem label_budget [DecidableEq D] {Y : Type*} [DecidableEq Y]
    (a : X → A) (b : X → B) (v : X → Y) (tag : Y → D)
    (refineKey : ∀ x y, a x = a y → v x = v y → b x = b y)
    (known : ∀ x y, a x = a y → tag (v x) = tag (v y))
    {p : Y → ℝ} (pos : ∀ i, 0 ≤ p i) (ok : Summable p) (x : X) :
    ∑ y ∈ cell a x, ObservedEntropy.given tag p (v y) / (cell b y).card ≤ 1 := by
  let s := cell a x
  have proj : ∀ y ∈ s, v y ∈ s.image v := fun y hy => mem_image_of_mem _ hy
  rw [← sum_fiberwise_of_maps_to proj]
  have same : ∀ i ∈ s.image v, ∀ j ∈ s.image v, tag i = tag j := by
    intro i hi j hj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hj
    exact known _ _ (((mem_filter.mp hu).2).trans (mem_filter.mp hw).2.symm)
  apply le_trans _ (ObservedEntropy.fiber_bound tag pos ok _ same)
  apply sum_le_sum
  intro i hi
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
  have sub : s.filter (fun y => v y = v u) ⊆ cell b u := by
    intro y hy
    obtain ⟨mem, e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _, refineKey _ _
      (((mem_filter.mp mem).2).trans (mem_filter.mp hu).2.symm) e⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := fun y => (1 : ℝ) / (cell b y).card)
    sub (fun y _ _ => (div_pos one_pos (positive b y)).le)
  rw [normalize] at bound
  have scale := mul_le_mul_of_nonneg_left bound (ObservedEntropy.given_nonneg tag pos (v u))
  rw [mul_one, mul_sum] at scale
  apply le_trans _ scale
  apply sum_le_sum
  intro y hy
  rw [(mem_filter.mp hy).2, mul_one_div]

/-- For a predictor uniform on a finite alphabet, each one-symbol
refinement costs at most log of the alphabet size on average. -/
theorem alphabet (a : X → A) (b : X → B) {Y : Type*} [DecidableEq Y]
    (v : X → Y) (s : Finset Y) (ne : s.Nonempty) (mem : ∀ x, v x ∈ s)
    (refineKey : ∀ x y, a x = a y → v x = v y → b x = b y) :
    ∑ x, remaining a x - ∑ x, remaining b x ≤ (Fintype.card X : ℝ) * log s.card := by
  let p (i : Y) : ℝ := if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have sp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have mass : HasSum p 1 := by
    have e : HasSum p (∑ i ∈ s, p i) := hasSum_sum_of_ne_finset_zero (s := s)
      (fun i hi => by simp [p, hi])
    have m : ∑ i ∈ s, p i = 1 := by
      rw [sum_congr rfl (g := fun _ => (s.card : ℝ)⁻¹) (fun i hi => by simp [p, hi]),
        sum_const, nsmul_eq_mul, mul_inv_cancel₀ sp.ne']
    rwa [m] at e
  have pos (i : Y) : 0 ≤ p i := by unfold p; split <;> simp [sp.le]
  let tag : Y → Unit := fun _ => ()
  have fixed (x : X) : ObservedEntropy.given tag p (v x) = (s.card : ℝ)⁻¹ := by
    simp only [ObservedEntropy.given, ObservedEntropy.dist, tag, ite_true, mass.tsum_eq, div_one]
    simp [p, mem]
  have budget := label_budget a b v tag refineKey (fun _ _ _ => rfl) pos mass.summable
  have h := predicted a b _ (fun x => by rw [fixed]; exact inv_pos.mpr sp) budget
  simpa only [fixed, log_inv, neg_neg, sum_const, card_univ, nsmul_eq_mul] using h

/-- Average over all offsets at once. F i is total log class size after
i symbols, G i the total prediction cost of a width-k window. Only full
windows need be predicted. The first and last k positions together
lose at most 2 k² L. -/
theorem sliding {F G : ℕ → ℝ} {m k : ℕ} (hk : k ≤ m) {L : ℝ} (hl : 0 ≤ L)
    (last : F m = 0) (step : ∀ i < m, F i - F (i + 1) ≤ L)
    (window : ∀ i, i + k ≤ m → F i - F (i + k) ≤ G i)
    (pos : ∀ i, 0 ≤ G i) :
    k * F 0 - 2 * (k : ℝ) ^ 2 * L ≤ ∑ i ∈ range m, G i := by
  have path (i j : ℕ) (h : i + j ≤ m) : F i - F (i + j) ≤ j * L := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, Nat.add_succ]
      linarith [ih (by omega), step (i + j) (by omega)]
  let d := m - k
  -- The two incomplete ends together cost at most twice the window length times L.
  have edge (i : ℕ) (hi : i ∈ range k) : F 0 - 2 * k * L ≤ F i - F (d + i) := by
    have ik := mem_range.mp hi
    have left := path 0 i (by omega)
    rw [zero_add] at left
    have right := path (d + i) (k - i) (by omega)
    rw [show d + i + (k - i) = m by omega, last] at right
    rw [Nat.cast_sub ik.le] at right
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  -- Reindex the interior so consecutive differences telescope along each offset.
  have shift : (∑ i ∈ range k, (F i - F (d + i))) =
      ∑ i ∈ range d, (F i - F (i + k)) := by
    have e := sum_range_add F d k
    rw [Nat.add_comm d k, sum_range_add] at e
    simp only [sum_sub_distrib, Nat.add_comm _ k]
    linarith
  have start := sum_le_sum edge
  rw [sum_const, card_range, nsmul_eq_mul, shift] at start
  have mid := sum_le_sum (s := range d) (fun i hi => window i (by
    have := mem_range.mp hi
    omega))
  have finish := sum_le_sum_of_subset_of_nonneg (f := G)
    (range_mono (show d ≤ m by omega)) (fun i _ _ => pos i)
  linarith

end PrefixCost
