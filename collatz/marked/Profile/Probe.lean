import Profile.Tree

/-!
# Testing a terminal label without reading it

The block estimate allows a test to read counts, never labels. We turn
this into information about the terminal integer y by asking what can
be done *from* y. Put a bounded test on the old counts and another on
the number of ones in one additional block. Conditional on y the latter
has a calculable total weight. Replacing it by its Bernoulli average
leaves a small signed discrepancy, even with the first test in place.

We may first insist on r entire blocks of zeros. The only possible
path then takes y to 2^(rd)y. Its tiny but fixed weight is divided out
once. This lets us rotate the residue being tested without gaining
access to positions inside a block.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge

/-- Pair a test on the past with a reward depending on the terminal label. -/
def observe (k : ℕ) (x : ℤ) (Z : Word → ℝ) (F : ℤ → ℝ) : ℝ :=
  paths k x (fun w y => Z w * F y)

/-- A reward is negligible if even the best choice of signs on past
histories gives a small sum. The constant may depend on the reward. -/
def Small (d : ℕ) (c : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ h : ℕ, ∀ x : ℤ, ∀ Z : Word → ℝ, Reads d (h*d) Z →
    |observe (h*d) x Z F| ≤ A * rate c (h*d)

/-- The class of negligible rewards is closed under addition. We only
need finite sums with a number of terms independent of the depth. -/
theorem Small.add {d : ℕ} {c : ℝ} {F G : ℤ → ℝ} (hf : Small d c F) (hg : Small d c G) :
    Small d c (fun y => F y + G y) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨B,hb,hg⟩ := hg
  refine ⟨A+B, by positivity, ?_⟩
  intro h x Z hz
  simp only [observe, mul_add, paths_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf h x Z hz) (hg h x Z hz))

/-- Multiplication by a fixed scalar can be expensive, but cannot change
the rate. This is used to undo the small probability of a suffix. -/
theorem Small.scale {d : ℕ} {c : ℝ} {F : ℤ → ℝ} (hf : Small d c F) (a : ℝ) (ha : 0 < a) :
    Small d c (fun y => a * F y) := by
  obtain ⟨A,hA,hf⟩ := hf
  refine ⟨a*A, by positivity, ?_⟩
  intro h x Z hz
  unfold observe
  simp_rw [mul_left_comm (Z _) a]
  rw [paths_mul, abs_mul, abs_of_pos ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf h x Z hz) ha.le

/-- Extend Z by a test on the new count. Both cumulative counts are
observed, hence so is their difference. -/
def probe (k : ℕ) (Z : Word → ℝ) (g : ℕ → ℝ) (w : Word) : ℝ :=
  Z (w.take k) * g (ones w - ones (w.take k))

/-- On a concatenation the test separates exactly at the cut. -/
theorem probe_append {k : ℕ} (Z : Word → ℝ) (g : ℕ → ℝ)
    {u : Word} (hu : u.length = k) (v : Word) :
    probe k Z g (u++v) = Z u * g (ones v) := by
  simp [probe, ← hu, ones_append]

/-- The suffix can contain any number of whole blocks. Equality of the
two cumulative counts is sufficient even for the all-zero constraint. -/
theorem Reads.probe {d k l : ℕ} {Z : Word → ℝ} {g : ℕ → ℝ}
    (hz : Reads d k Z) (hk : d ∣ k) (hl : d ∣ l) (hg : ∀ i, |g i| ≤ 1) :
    Reads d (k+l) (Profile.probe k Z g) := by
  have ht (w : Word) (hw : w.length = k+l) : (w.take k).length = k := by
    rw [List.length_take, hw, min_eq_left (by omega)]
  constructor
  · intro w hw
    rw [Profile.probe, abs_mul]
    exact (mul_le_mul (hz.bound _ (ht w hw)) (hg _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · intro u v hu hv he
    have e : visible d k (u.take k) (v.take k) := by
      intro i hi hdi
      simp only [List.take_take,min_eq_left hi]
      exact he _ (by omega) hdi
    unfold Profile.probe
    rw [hz.same _ _ (ht u hu) (ht v hv) e, visible_ones he hu hv (dvd_add hk hl),
      he k (by omega) hk]

/-- What one complete block from y pays above a fresh Bernoulli block.
Both sides test the number of successes, with no pruning on the left. -/
def excess (d : ℕ) (g : ℕ → ℝ) (y : ℤ) : ℝ :=
  paths d y (fun w _ => g (ones w)) - avg d (fun w => g (ones w))

/-- Regroup the two averages by the same prefix. Keeping the signed
difference inside the prefix sum is essential for the next comparison. -/
theorem probe_identity (k d : ℕ) (x : ℤ) (Z : Word → ℝ) (g : ℕ → ℝ) :
    full (k+d) x (probe k Z g) -
      full k x (fun u => avg d (fun v => probe k Z g (u++v))) =
    observe k x Z (excess d g) := by
  -- Cut at the old endpoint. In the first summand the suffix still tests
  -- integrality there. In the other summand it is independent of the endpoint.
  rw [full_paths, full_paths, paths_cut, ← paths_sub]
  apply paths_congr
  intro u hu y
  simp_rw [probe_append Z g hu]
  rw [paths_mul, avg_mul, excess, mul_sub]

/-- The block estimate therefore bounds each of these rewards. -/
theorem excess_bound {d : ℕ} {B c : ℝ} (hb : BlockBound d B c)
    {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (h : ℕ) (x : ℤ)
    (Z : Word → ℝ) (hz : Reads d (h*d) Z) :
    |observe (h*d) x Z (excess d g)| ≤ B * rate c (h*d) := by
  rw [← probe_identity]
  exact hb h x _ (hz.probe (dvd_mul_left _ _) (dvd_refl _) hg)

/-- The test that forces all bits to be zero. -/
def noneHit (m : ℕ) : ℝ := if m = 0 then 1 else 0

/-- All the surviving doublings lead to a single possible endpoint,
regardless of divisibility by three at the start. -/
theorem doublings (n : ℕ) (x : ℤ) (F : ℤ → ℝ) :
    paths n x (fun w y => noneHit (ones w) * F y) = q^n * F (2^n*x) := by
  induction n generalizing x with
  | zero => simp [paths,noneHit,ones]
  | succ n ih =>
    rw [paths]
    simp only [ones, noneHit, Nat.succ_ne_zero, ↓reduceIte, zero_mul,
      paths_zero, mul_zero, ite_self, add_zero]
    change q * paths n (2*x) (fun w y => noneHit (ones w) * F y) = _
    rw [ih, pow_succ' q, pow_succ (2:ℤ), mul_assoc, mul_assoc]

/-- Append a stretch of zeros, then evaluate F. This is where a
count-only test becomes a way of changing the argument of a reward. -/
theorem rotate (k n : ℕ) (x : ℤ) (Z : Word → ℝ) (F : ℤ → ℝ) :
    observe (k+n) x (probe k Z noneHit) F =
      q^n * observe k x Z (fun y => F (2^n*y)) := by
  unfold observe
  rw [paths_cut, ← paths_mul k]
  apply paths_congr
  intro u hu y
  simp_rw [probe_append Z noneHit hu, mul_assoc (Z u)]
  rw [paths_mul, doublings, mul_left_comm]

/-- The number r of preliminary zero blocks is fixed *before* asking
for the uniform constant. We do not obtain a useful numerical value. -/
theorem rotated_excess {d : ℕ} {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hb : BlockBound d B c) {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (r : ℕ) :
    Small d c (fun y => excess d g (2^(r*d)*y)) := by
  have hq : 0 < q := by norm_num [q]
  refine ⟨B / q^(r*d), by positivity, ?_⟩
  intro h x Z hz
  -- The zero-count event on the intervening blocks is visible. Its only possible
  -- suffix is a string of doublings, so the endpoint is rotated in a known way.
  have hz' : Reads d ((h+r)*d) (probe (h*d) Z noneHit) := by
    rw [add_mul]
    exact hz.probe (dvd_mul_left _ _) (dvd_mul_left _ _)
      (by intro i; unfold noneHit; split <;> norm_num)
  -- Dividing by q^(r*d) is costly but r is fixed before the old depth h*d
  -- varies. No uniformity in r is needed.
  have he := excess_bound hb hg (h+r) x _ hz'
  rw [add_mul, rotate, abs_mul, abs_of_pos (pow_pos hq _)] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (q^_)]
  exact he.trans (mul_le_mul_of_nonneg_left (rate_mono hc (by omega)) hB.le)

end Collatz.Profile
