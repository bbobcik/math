module

public import Collatz.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditioning on countably many histories

Conditional finite observations at countably many possible histories.
Impossible histories get the zero vector and make zero contribution.
All entropy identities hold for dependent observations.
-/

@[expose] public section
noncomputable section
namespace Information.Sample
open ObservedEntropy Real Finset

variable {X I A B : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (s : Information.Sample X) (e : X → I)

/-- Probability of the history. -/
def weight (i : I) := dist e s.p i

/-- Conditional observation law at a history. -/
def cond (a : X → A) (i : I) (y : A) :=
  dist (fun x => (e x, a x)) s.p (i, y) / s.weight e i

/-- Expected entropy after the history is observed. -/
def after (a : X → A) := s.H (fun x => (e x, a x)) - s.H e

/-- Grouping samples by their history preserves all probability mass. -/
theorem weights : HasSum (s.weight e) 1 := by
  let f (z : I × X) := if e z.2 = z.1 then s.p z.2 else 0
  have t : HasSum f 1 := StationaryWords.sum_cols
    (fun z => by unfold f; split <;> simp [s.pos])
    (fun x => hasSum_ite_eq' (e x) (s.p x)) s.total
  exact t.prod_fiberwise (fiber e s.total.summable)

/-- Even an unreachable history has a well-defined nonnegative weight. -/
theorem weight_pos (i : I) : 0 ≤ s.weight e i := (probability e s.total s.pos i).1

/-- Conditional cell masses are nonnegative, with division by zero giving zero in Lean. -/
theorem cond_pos (a : X → A) (i : I) (y : A) : 0 ≤ s.cond e a i y :=
  div_nonneg (probability _ s.total s.pos _).1 (s.weight_pos e i)

/-- The unnormalized joint mass factors even at a null history. -/
theorem factor (a : X → A) (i : I) (y : A) :
    s.weight e i * s.cond e a i y = dist (fun x => (e x, a x)) s.p (i, y) := by
  unfold cond
  rcases (s.weight_pos e i).eq_or_lt with z | h
  · rw [← z, zero_mul]
    apply le_antisymm (probability _ s.total s.pos _).1
    rw [z]
    apply hasSum_le _ (fiber _ s.total.summable _) (fiber e s.total.summable i)
    intro x
    by_cases b : e x = i
    · simp [b]; split <;> simp [s.pos]
    simp [b]
  exact mul_div_cancel₀ _ h.ne'

/-- Normalization requires a history that actually occurs with positive probability. -/
theorem cond_sum [Fintype A] (a : X → A) {i : I} (live : 0 < s.weight e i) :
    ∑ y, s.cond e a i y = 1 := by
  apply mul_left_cancel₀ live.ne'
  rw [mul_sum, mul_one]
  simp only [s.factor]
  apply (hasSum_sum (s := univ) fun y _ =>
    fiber (fun x => (e x, a x)) s.total.summable (i, y)).unique
  apply (fiber e s.total.summable i).congr_fun
  intro x
  by_cases b : e x = i <;> simp [b]

/-- Summing conditional entropy over histories recovers the difference
of the joint entropy and the history entropy. -/
theorem chain [Fintype A] (a : X → A) :
    HasSum (fun i => s.weight e i * FiniteEntropy.H (s.cond e a i)) (s.after e a) := by
  have joint := (s.output (fun x => (e x, a x))).prod_fiberwise
    (fun _ => hasSum_fintype _)
  apply (joint.sub (s.output e)).congr_fun
  intro i
  change _ = (∑ y, negMulLog (dist (fun x => (e x, a x)) s.p (i, y))) - negMulLog (s.weight e i)
  simp only [← s.factor e a, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, FiniteEntropy.H]
  rcases (s.weight_pos e i).eq_or_lt with z | h
  · simp [← z]
  rw [s.cond_sum e a h]
  ring

/-- A conditional average can also be evaluated directly on the
unconditional finite output law. -/
theorem tower [Fintype A] (a : X → A) (g : A → ℝ) :
    HasSum (fun i => s.weight e i * ∑ y, s.cond e a i y * g y)
      (∑ y, dist a s.p y * g y) := by
  have t (y : A) : HasSum (fun i => dist (fun x => (e x, a x)) s.p (i, y)) (dist a s.p y) := by
    let f (z : I × X) := if (e z.2, a z.2) = (z.1, y) then s.p z.2 else 0
    have joint : HasSum f (dist a s.p y) := by
      apply StationaryWords.sum_cols _ _ (fiber a s.total.summable y)
      · intro z; unfold f; split <;> simp [s.pos]
      intro x
      by_cases b : a x = y
      · simpa [f, b] using hasSum_ite_eq' (e x) (s.p x)
      simp [f, b]
    exact joint.prod_fiberwise fun i => fiber _ s.total.summable _
  apply (hasSum_sum (s := univ) fun y _ => (t y).mul_right (g y)).congr_fun
  intro i
  simp only [mul_sum, ← mul_assoc, s.factor]

/-- A deterministic recoding may use the known history, for example
to insert the carry into a sum of two digit blocks. -/
theorem recode [Fintype A] (a : X → A) (b : X → B) (i : I) (t : A → B)
    (agree : ∀ x, e x = i → b x = t (a x)) (z : B) :
    s.cond e b i z = ∑ y, if t y = z then s.cond e a i y else 0 := by
  let f (y : A) (x : X) :=
    if t y = z then (if (e x, a x) = (i, y) then s.p x else 0) else 0
  have one (y : A) : HasSum (f y)
      (if t y = z then dist (fun x => (e x, a x)) s.p (i, y) else 0) := by
    by_cases h : t y = z
    · simpa only [f, h, ↓reduceIte] using fiber (fun x => (e x, a x)) s.total.summable (i, y)
    simp [f, h]
  have eq := (fiber (fun x => (e x, b x)) s.total.summable (i, z)).unique
    ((hasSum_sum (s := univ) (fun y _ => one y)).congr_fun (by
      intro x
      by_cases h : e x = i
      · rw [agree x h]
        simp only [f, Prod.mk.injEq, h, true_and]
        rw [sum_eq_single (a x)]
        · simp
        · intro y _ ne; simp [Ne.symm ne]
        · simp
      simp [f, h]))
  unfold cond
  rw [eq]
  simp only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul]

/-- Joint observation of a pair of finite variables, displayed as a table. -/
def table (a : X → A) (b : X → B) (i : I) (y : A) (z : B) :=
  s.cond e (fun x => (a x, b x)) i (y, z)

variable [Fintype A] [Fintype B]

/-- Summing out the second label recovers the first conditional distribution. -/
theorem rows (a : X → A) (b : X → B) (i : I) :
    FiniteEntropy.row (s.table e a b i) = s.cond e a i := by
  funext y
  rw [s.recode e (fun x => (a x, b x)) a i Prod.fst (fun _ _ => rfl), Fintype.sum_prod_type]
  rw [sum_comm (s := univ) (t := univ) (f := fun x z => if x = y then s.cond e (fun x => (a x,
      b x)) i (x, z) else 0)]
  simp [FiniteEntropy.row, table]

/-- Summing out the first label recovers the second conditional distribution. -/
theorem cols (a : X → A) (b : X → B) (i : I) :
    FiniteEntropy.col (s.table e a b i) = s.cond e b i := by
  funext y
  rw [s.recode e (fun x => (a x, b x)) b i Prod.snd (fun _ _ => rfl), Fintype.sum_prod_type]
  simp [FiniteEntropy.col, table]

/-- A positive history weight permits the finite joint entropy lemmas inside this cell. -/
theorem table_law (a : X → A) (b : X → B) {i : I} (live : 0 < s.weight e i) :
    FiniteEntropy.Law (s.table e a b i) :=
  ⟨fun _ _ => s.cond_pos _ _ _ _, by rw [s.rows]; exact s.cond_sum _ _ live⟩

/-- Average conditional mutual information of two observations. -/
theorem mutual_sum (a : X → A) (b : X → B) :
    HasSum (fun i => s.weight e i * FiniteEntropy.info (s.table e a b i))
      (s.after e a + s.after e b - s.after e (fun x => (a x, b x))) := by
  apply (((s.chain e a).add (s.chain e b)).sub (s.chain e (fun x => (a x, b x)))).congr_fun
  intro i
  simp only [FiniteEntropy.info, s.rows, s.cols, FiniteEntropy.H, Fintype.sum_prod_type,
    table, mul_sub, mul_add]

end Information.Sample
