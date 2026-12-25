import Profile.Block
import CPrimeStatement

/-!
# Integral inverse paths and the two sampling rules

A zero from x goes to 2x. A one goes to (2x−1)/3 if this is an integer.
This file keeps even the paths that end at a multiple of three. Such a
vertex has only the doubling child, also a multiple of three, so the unit
test at the *end* implements pruning at every vertex.

There are two ways to sum. The Bernoulli average in `full` samples even
illegal words, filters by one final congruence and compensates each one
by a factor of three. The recursion below visits only integral children
and charges the same factor 3/4 at every step. Their equality lets us
use the signed estimate and then inspect the actual integer at a cut.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge ApplegateLagarias

/-- Weight per tick after the factor of three cancels the Bernoulli bias. -/
def q : ℝ := 3/4

/-- Sum over integral paths, retaining both the chronological inverse word
and its endpoint. The starting label is allowed to be negative or zero. -/
def paths : ℕ → ℤ → (Word → ℤ → ℝ) → ℝ
  | 0, x, F => F [] x
  | n+1, x, F =>
    q * paths n (2*x) (fun w y => F (false::w) y) +
    if 3 ∣ 2*x-1 then q * paths n ((2*x-1)/3) (fun w y => F (true::w) y) else 0

/-- A terminal unit is counted with weight one, any multiple of three
with weight zero. This also implements the convention at depth zero. -/
def live (y : ℤ) : ℝ := if 3 ∣ y then 0 else 1

/-- Pruned, unnormalized expectation. The probability law of a uniform
leaf requires division by the mass of the constant test one. -/
def pruned (n : ℕ) (x : ℤ) (Z : Word → ℝ) : ℝ :=
  paths n x (fun w y => Z w * live y)

/-- Equality of tests is needed only at words of the chosen length. -/
theorem paths_congr (n : ℕ) (x : ℤ) {F G : Word → ℤ → ℝ}
    (h : ∀ w : Word, w.length = n → ∀ y, F w y = G w y) :
    paths n x F = paths n x G := by
  induction n generalizing x F G with
  | zero => exact h [] rfl x
  | succ n ih =>
    rw [paths, paths, ih (2*x) (F:=fun w y => F (false::w) y)
        (G:=fun w y => G (false::w) y) (fun w hw => h _ (by simp [hw])),
      ih ((2*x-1)/3) (F:=fun w y => F (true::w) y)
        (G:=fun w y => G (true::w) y) (fun w hw => h _ (by simp [hw]))]

/-- Linearity is used on signed tests. Neither summand needs to be positive. -/
theorem paths_add (n : ℕ) (x : ℤ) (F G : Word → ℤ → ℝ) :
    paths n x (fun w y => F w y + G w y) = paths n x F + paths n x G := by
  induction n generalizing x F G with
  | zero => rfl
  | succ n ih =>
    rw [paths, paths, paths, ih, ih]
    split <;> ring

/-- Put a deterministic scalar outside the path sum. -/
theorem paths_mul (n : ℕ) (x : ℤ) (a : ℝ) (F : Word → ℤ → ℝ) :
    paths n x (fun w y => a * F w y) = a * paths n x F := by
  induction n generalizing x F with
  | zero => rfl
  | succ n ih =>
    rw [paths, paths, ih, ih]
    split <;> ring

/-- Difference of expectations as one signed path sum. -/
theorem paths_sub (n : ℕ) (x : ℤ) (F G : Word → ℤ → ℝ) :
    paths n x (fun w y => F w y - G w y) = paths n x F - paths n x G := by
  simp_rw [sub_eq_add_neg, ← neg_one_mul (G _ _)]
  rw [paths_add, paths_mul, neg_one_mul]

/-- A path carrying zero reward contributes nothing, including at a dead end. -/
@[simp] theorem paths_zero (n : ℕ) (x : ℤ) : paths n x (fun _ _ => 0) = 0 := by
  simpa using paths_mul n x 0 (fun _ _ => 1)

/-- Cut at time k. The suffix must start from the label actually reached,
and its bits go after the earlier ones. This is a counting identity. -/
theorem paths_cut (k n : ℕ) (x : ℤ) (F : Word → ℤ → ℝ) :
    paths (k+n) x F =
      paths k x (fun u y => paths n y (fun v z => F (u++v) z)) := by
  induction k generalizing x F with
  | zero => simp [paths]
  | succ k ih => rw [Nat.succ_add, paths, ih, ih, paths]; rfl

/-- At each success, the divisibility test drops by one trit and the
weight gains a factor of three. It is the equality 3·(1/4) = 3/4 that
makes this conversion specific to the unweighted inverse tree. -/
theorem full_paths (n : ℕ) (x : ℤ) (Z : Word → ℝ) :
    full n x Z = paths n x (fun w _ => Z w) := by
  -- Condition on the first bit of the trial word. The density for an integral
  -- odd inverse contributes a factor three, compensating for the smaller
  -- probability of that bit.
  induction n generalizing x Z with
  | zero => simp [full,avg,raw,ones,paths]
  | succ n ih =>
    have h₀ (w : Word) : raw x (false::w) = raw (2*x) w := by
      simp only [raw,ones,hit_false]
    rw [paths, ← ih (2*x) (fun w => Z (false::w)),
      ← ih ((2*x-1)/3) (fun w => Z (true::w))]
    unfold full
    rw [avg]
    simp_rw [h₀]
    by_cases h : 3 ∣ 2*x-1
    · have h₁ (w : Word) : Z (true::w) * raw x (true::w) =
          3 * (Z (true::w) * raw ((2*x-1)/3) w) := by
        simp only [raw,ones,hit_true,h,true_and,pow_succ]
        split <;> ring
      simp_rw [h₁]
      rw [avg_mul, ite_eq_left h, q]
      ring
    · have h₁ (w : Word) : Z (true::w) * raw x (true::w) = 0 := by
        simp [raw,ones,hit_true,h]
      simp_rw [h₁]
      rw [avg_const, ite_eq_right h, q]
      ring

/-- A nonunit can never become a unit by legal inverse steps. -/
theorem dead (n : ℕ) (x : ℤ) (hx : 3 ∣ x) (Z : Word → ℝ) : pruned n x Z = 0 := by
  induction n generalizing x Z with
  | zero => simp [pruned,paths,live,hx]
  | succ n ih =>
    have h : ¬3 ∣ 2*x-1 := by omega
    unfold pruned at *
    rw [paths, ite_eq_right h, ih (2*x) (by omega) (fun w => Z (false::w))]
    ring

/-- On a unit, legality of a *pruned* odd step requires the stronger
test modulo nine. The residue five permits an integral, dead child. -/
theorem pruned_succ (n : ℕ) (x : ℤ) (Z : Word → ℝ) :
    pruned (n+1) x Z =
      q * pruned n (2*x) (fun w => Z (false::w)) +
      if x%9 = 2 ∨ x%9 = 8 then
        q * pruned n ((2*x-1)/3) (fun w => Z (true::w)) else 0 := by
  by_cases h : x%9 = 2 ∨ x%9 = 8
  · simp only [pruned,paths,show 3 ∣ 2*x-1 by omega,h,↓reduceIte]
  -- There is one more case than the congruence test modulo three sees. A legal
  -- division at residue five produces a multiple of three.
  by_cases hu : 3 ∣ 2*x-1
  · have hd := dead n ((2*x-1)/3) (by omega) (fun w => Z (true::w))
    unfold pruned at *
    rw [paths, ite_eq_left hu, ite_eq_right h, hd, mul_zero]
  · simp only [pruned,paths,hu,h,↓reduceIte]

/-- At fixed depth the same integer cannot arise from two histories,
since its forward orbit determines all its bits. The upstream result
`leaves_eq` proves that comparison with the forward set cardinality. -/
theorem pruned_count (n : ℕ) (x : ℤ) (hx : ¬3 ∣ x) :
    pruned n x (fun _ => 1) = q^n * (countStar n x : ℝ) := by
  rw [← leaves_eq _ _ hx]
  induction n generalizing x with
  | zero => simp [pruned,paths,live,hx,leaves]
  | succ n ih =>
    rw [pruned_succ, ih (2*x) (by omega), leaves, pow_succ]
    split
    · rw [ih _ (by omega), Nat.cast_add]
      ring
    · simp only [add_zero]
      ring

/-- Uniform two-sided bounds from singletaps C′. The lower bound will
authorize division by the level mass, even at depth zero or at a moving root. -/
theorem mass_bounds :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ n : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      a ≤ pruned n x (fun _ => 1) ∧ pruned n x (fun _ => 1) ≤ A := by
  obtain ⟨a,A,ha,hA,h⟩ := countStar_bounds
  refine ⟨a,A,ha,hA,?_⟩
  intro n x hx
  obtain ⟨hl,hu⟩ := h n x hx
  -- The upstream bounds are for cardinalities. Their common exponential factor
  -- cancels exactly against the weight q^n of one path.
  have he (v : ℝ) : q^n * (v * (4/3:ℝ)^n) = v := by
    rw [mul_left_comm, ← mul_pow]
    norm_num [q]
  rw [pruned_count _ _ hx]
  have hq : 0 ≤ q^n := by unfold q; positivity
  exact ⟨(he a).symm.trans_le (mul_le_mul_of_nonneg_left hl hq),
    (mul_le_mul_of_nonneg_left hu hq).trans_eq (he A)⟩

end Collatz.Profile
