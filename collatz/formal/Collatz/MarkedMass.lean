module

public import Collatz.DepthStatement
public import Collatz.TritDifferences
public import Collatz.BinomialQuarter

/-! Finite ternary cylinder masses with a marked number of odd ticks.
The zero-precision mass is the binomial clock law; at positive
precision the two inverse branches update the count separately. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory TritPrice

/-- Mass at tick depth k, trit precision n, and marked count m. -/
def markedMass : ℕ → ℕ → ℕ → ℕ → ℝ
  | k, 0, m, _ => binomialQuarter k m
  | 0, n+1, m, z => if m = 0 then (treeMass 0).mass (n+1) z else 0
  | k+1, n+1, m, z => 3/4 * markedMass k (n+1) m (2*z) +
      (if m = 0 then 0 else 1/4 * oddPull (markedMass k n (m-1)) z)

/-- The probability mass at a unit, expressed as a density. -/
def markedLevel (k n m : ℕ) (x : TernaryUnit) :=
  markedMass k n m (x.val n) * unitScale n

/-- Each marked cylinder mass is nonnegative. -/
theorem marked_nonneg (k n m z : ℕ) : 0 ≤ markedMass k n m z := by
  induction k generalizing n m z with
  | zero =>
    cases n with
    | zero => exact binomial_nonneg _ _
    | succ n =>
      rw [markedMass]
      split
      · exact div_nonneg (quotient_nonneg _ _ _) (scale_pos _).le
      · exact le_rfl
  | succ k ih =>
    cases n with
    | zero => exact binomial_nonneg _ _
    | succ n =>
      rw [markedMass]
      apply add_nonneg (mul_nonneg (by norm_num) (ih _ _ _))
      split
      · exact le_rfl
      · unfold oddPull
        split
        · exact mul_nonneg (by norm_num) (ih _ _ _)
        · norm_num

/-- There are no histories with more odd ticks than total ticks. -/
theorem marked_zero {k m : ℕ} (h : k < m) (n z : ℕ) : markedMass k n m z = 0 := by
  induction k generalizing n m z with
  | zero =>
    cases n <;> simp [markedMass,binomial_zero h,show m ≠ 0 by omega]
  | succ k ih =>
    cases n with
    | zero => exact binomial_zero h
    | succ n =>
      rw [markedMass,ih (by omega) (n+1) (2*z)]
      have hm : m ≠ 0 := by omega
      rw [ite_eq_right hm]
      simp only [mul_zero,zero_add]
      have odd : markedMass k n (m-1) = fun _ => 0 := by
        funext z
        exact ih (by omega) n z
      rw [odd]
      simp [oddPull]

/-- Summing all marked layers gives the original tree probability. -/
theorem marked_sum {k N : ℕ} (h : k ≤ N) (n z : ℕ) :
    ∑ m ∈ range (N+1), markedMass k n m z = (treeMass k).mass n z := by
  induction k generalizing N n z with
  | zero =>
    cases n with
    | zero => simpa [markedMass,treeMass,quotient,unitScale] using (binomial_sum (k := 0) h)
    | succ n =>
      simp only [markedMass]
      rw [sum_range_succ']
      simp
  | succ k ih =>
    cases n with
    | zero => simpa [markedMass,treeMass,quotient,unitScale] using (binomial_sum h)
    | succ n =>
      have hn : k ≤ N := by omega
      have hn' : k ≤ N-1 := by omega
      have shift : (∑ m ∈ range (N+1),
          (if m = 0 then 0 else 1/4 * oddPull (markedMass k n (m-1)) z)) =
          1/4 * oddPull (fun y => ∑ m ∈ range N, markedMass k n m y) z := by
        rw [sum_range_succ']
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,← mul_sum]
        unfold oddPull
        split <;> simp
      simp only [markedMass,sum_add_distrib,← mul_sum,shift]
      have a := ih hn (n+1) (2*z)
      have b (y : ℕ) : (∑ m ∈ range N, markedMass k n m y) = (treeMass k).mass n y := by
        simpa [Nat.sub_add_cancel (show 1 ≤ N by omega)] using ih hn' n y
      simp_rw [b]
      rw [a,tree_mass_step]

/-- A marked cylinder depends only on its displayed trits. -/
theorem marked_digits (k n m : ℕ) : OnDigits n (markedMass k n m) := by
  induction k generalizing n m with
  | zero =>
    intro x y he
    cases n with
    | zero => rfl
    | succ n =>
      simp only [markedMass]
      split
      · change quotient 0 (n+1) x / unitScale (n+1) = quotient 0 (n+1) y / unitScale (n+1)
        rw [quotient_digits 0 (n+1) he]
      · rfl
  | succ k ih =>
    intro x y he
    cases n with
    | zero => rfl
    | succ n =>
      simp only [markedMass]
      rw [ih (n+1) m (he.mul_left 2), (ih n (m-1)).pull he]

/-- Averaging the three children of the unmarked mass divides its
parent mass by three. This also covers noncanonical representatives. -/
theorem tree_mass_down (k n z : ℕ) :
    down n ((treeMass k).mass (n+1)) z = (treeMass k).mass n z / 3 := by
  have e := quotient_down k n z
  have scale : unitScale (n+1) = 3*unitScale n := by unfold unitScale; rw [pow_succ]; ring
  simp only [treeMass,down] at e ⊢
  rw [scale]
  field_simp [ne_of_gt (scale_pos n)]
  linarith

/-- The average distributes over the two weighted tick branches. -/
theorem marked_down_step (k n m z : ℕ) :
    down n (markedMass (k+1) (n+1) m) z =
      3/4 * down n (fun x => markedMass k (n+1) m (2*x)) z +
        (if m=0 then 0 else 1/4 * down n (oddPull (markedMass k n (m-1))) z) := by
  unfold down
  simp only [markedMass]
  split <;> ring

/-- Averaging a marked vector gives one third of its parent mass. -/
theorem marked_down (k n m z : ℕ) :
    down n (markedMass k (n+1) m) z = markedMass k n m z / 3 := by
  induction k generalizing n m z with
  | zero =>
    cases n with
    | zero =>
      by_cases hm : m = 0
      · subst m
        simpa [markedMass,binomialQuarter,treeMass,quotient,unitScale] using tree_mass_down 0 0 z
      · have bz := binomial_zero (k := 0) (m := m) (by omega)
        simp [markedMass,hm,bz,down]
    | succ n =>
      by_cases hm : m = 0
      · subst m
        simpa only [markedMass,ite_true] using tree_mass_down 0 (n+1) z
      simp [markedMass,hm,down]
  | succ k ih =>
    rw [marked_down_step,down_double (marked_digits k (n+1) m), ih]
    cases n with
    | zero =>
      rw [down_pull_zero (marked_digits k 0 (m-1))]
      change _ = binomialQuarter (k+1) m / 3
      rw [binomial_step]
      simp only [markedMass]
      by_cases hm : m = 0 <;> simp only [hm,ite_true,ite_false] <;> ring
    | succ n =>
      rw [down_pull (marked_digits k (n+1) (m-1))]
      have eq : down n (markedMass k (n+1) (m-1)) = fun x => markedMass k n (m-1) x / 3 := by
        funext x; exact ih n (m-1) x
      rw [eq,markedMass]
      unfold oddPull
      by_cases hm : m = 0
      · simp only [hm,ite_true]; ring
      · simp only [hm,ite_false]
        by_cases hz : z%3 = 2 <;> simp only [hz,ite_true,ite_false] <;> ring

/-- The three marked child masses sum to their parent, including
at precision zero. -/
theorem marked_children (k i m z : ℕ) :
    ∑ a, children i (markedMass k (i+1) m) z a = markedMass k i m z := by
  have h := marked_down k i m z
  rw [sum_three]
  unfold children down at *
  rw [show (0 : ZMod 3).val = 0 by decide,show (1 : ZMod 3).val = 1 by decide,
    show (2 : ZMod 3).val = 2 by decide]
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  rw [Nat.mul_comm (3^i) 2]
  linarith

/-- A nonunit cylinder carries no marked mass at positive precision. -/
theorem marked_nonunit (k n m z : ℕ) (hz : z%3 = 0) :
    markedMass k (n+1) m z = 0 := by
  induction k generalizing n m z with
  | zero =>
    simp only [markedMass]
    split
    · change quotient 0 (n+1) z / unitScale (n+1) = 0
      rw [quotient_nonunit _ _ _ hz,zero_div]
    · rfl
  | succ k ih =>
    rw [markedMass,ih n m (2*z) (by omega)]
    unfold oddPull
    simp [hz]

/-- Beyond k trits the marked density is exactly the corresponding
pruned inverse count with its tick normalization. -/
theorem marked_exact_at {k n : ℕ} (h : k+1 ≤ n) (m z : ℕ) (hz : z%3 ≠ 0) :
    markedMass k n m z * unitScale n = (3/4:ℝ)^k * gaps k m z := by
  induction k generalizing n m z with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero =>
        simp [markedMass,treeMass,quotient,hz,gaps]
        exact inv_mul_cancel₀ (scale_pos _).ne'
      | succ m => simp [markedMass,gaps]
  | succ k ih =>
    obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
    have scale : unitScale (i+2) = 3*unitScale (i+1) := by
      unfold unitScale; rw [show i+2=(i+1)+1 by omega,pow_succ]; ring
    have even := ih (n := i+2) (by omega) m (2*z) (by omega)
    have odd (m : ℕ) (hu : oddParent z%3 ≠ 0) :=
      ih (n := i+1) (by omega) m (oddParent z) hu
    cases m with
    | zero =>
      simp only [markedMass,ite_true,add_zero,gaps,pow_succ] at *
      nlinarith
    | succ m =>
      simp only [markedMass,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,gaps,pow_succ]
      by_cases good : legal z
      · have o := odd m good.2
        have z2 : z%3=2 := good.1
        rw [ite_eq_left good]
        unfold oddPull
        rw [ite_eq_left z2,scale] at ⊢
        rw [scale] at even
        push_cast
        nlinarith
      · rw [ite_eq_right good]
        have zero : oddPull (markedMass k (i+1) m) z = 0 := by
          unfold legal at good
          unfold oddPull
          by_cases z2 : z%3=2
          · have bad : oddParent z%3 = 0 := by omega
            rw [ite_eq_left z2,marked_nonunit k i m _ bad]
          · rw [ite_eq_right z2]
        rw [zero,scale] at ⊢
        rw [scale] at even
        push_cast
        nlinarith

/-- The actual k+1 trits determine the same marked count at any
finer precision. -/
theorem marked_exact {k n : ℕ} (h : k+1 ≤ n) (m : ℕ) (x : TernaryUnit) :
    markedLevel k n m x = (3/4:ℝ)^k * gaps k m (x.val (k+1)) := by
  have hu : x.val n%3 ≠ 0 := by
    cases n with
    | zero => omega
    | succ n => exact x.unit n
  rw [markedLevel,marked_exact_at h m (x.val n) hu]
  congr 1
  by_cases hm : m ≤ k
  · have e : x.val n ≡ x.val (k+1) [MOD 3^(k+1)] := by
      unfold Nat.ModEq
      rw [x.project h,Nat.mod_eq_of_lt (x.lt _)]
    exact_mod_cast gaps_congr (e.of_dvd (pow_dvd_pow 3 (by omega : m+1 ≤ k+1)))
  · rw [overBudget (by omega),overBudget (by omega)]

end Collatz.InverseTree
