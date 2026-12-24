module

public import Collatz.GapFamilies
public import Collatz.PrefixCost
public import Collatz.PeriodicWords

/-!
# Prediction under an empirical distribution

Prediction with the empirical law of a finite ensemble. Its expected
logarithmic cost is the concrete residual entropy. Only observed blocks
are charged, so the assigned probabilities are strictly positive.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Real Finset ObservedEntropy

/-- At fixed length the list representation retains every letter of the word. -/
theorem Word.list_injective (n : ℕ) : Function.Injective (Word.list n) := by
  induction n with
  | zero =>
    intro x y
    change Unit at x y
    exact fun _ => @Subsingleton.elim Unit _ x y
  | succ n ih =>
    intro x y h
    rw [Word.list, Word.list, List.cons.injEq] at h
    exact Prod.ext h.1 (ih h.2)

variable {X : Type*} (T : Equiv.Perm X) (label : X → ℕ)

/-- Typed version of the consecutive window, with the length retained. -/
def window : (n : ℕ) → X → Word n
  | 0, _ => ()
  | n + 1, x => (label x, window n (T x))

/-- The structured window and successive list reads record the same trajectory. -/
theorem list_window (n : ℕ) (x : X) :
    Word.list n (window T label n x) = read T label n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [window, Word.list, read, ih]

variable [Fintype X] (w : X → ℝ)

/-- The empirical cylinder mass is the sum over its starting states. -/
theorem periodic_mass (n : ℕ) (u : Word n) [DecidableEq (Word n)] :
    periodic T label w (Word.list n u) =
      ∑ x, if window T label n x = u then w x else 0 := by
  simp only [periodic, Word.length, ← list_window, (Word.list_injective n).eq_iff]

/-- Every realized word receives at least its particular witness's weight. -/
theorem observed_pos (pos : ∀ x, 0 < w x) (n : ℕ) (x : X) :
    0 < periodic T label w (Word.list n (window T label n x)) := by
  classical
  rw [periodic_mass]
  apply sum_pos'
  · intro j _
    split <;> simp [(pos j).le]
  · exact ⟨x, mem_univ _, by simpa using pos x⟩

/-- Evaluate any real-valued score on words by averaging over states. -/
theorem empirical_sum (n : ℕ) (f : Word n → ℝ) :
    HasSum (fun u => periodic T label w (Word.list n u) * f u)
      (∑ x, w x * f (window T label n x)) := by
  classical
  have h := hasSum_sum (s := univ) (fun x _ =>
    hasSum_ite_eq' (window T label n x) (w x * f (window T label n x)))
  apply h.congr_fun
  intro u
  rw [periodic_mass, sum_mul]
  apply sum_congr rfl
  intro x _
  split
  · next e => rw [e]
  · exact zero_mul _

/-- Probability assigned to a particular window given its ternary label. -/
def predict (n : ℕ) (x : X) :=
  given (digits n) (fun u => periodic T label w (Word.list n u)) (window T label n x)

/-- The observed continuation has positive predicted probability under positive phase
weights. -/
theorem predict_pos (pos : ∀ x, 0 < w x) (h : periodic T label w ∈ domain) (n : ℕ) (x : X) :
    0 < predict T label w n x := by
  have a := observed_pos T label w pos n x
  have st := stationary h
  exact div_pos a (a.trans_le (dominates (digits n) (Word.total st n).summable
    (fun _ => (st.2.1 _).1) _))

/-- The expected surprise agrees with the entropy difference used
in the stationary optimization. -/
theorem prediction_cost (h : periodic T label w ∈ domain) (n : ℕ) :
    ∑ x, w x * -log (predict T label w n x) = residual (periodic T label w) n := by
  have st := stationary h
  let f (u : Word n) := -log (given (digits n) (fun v =>
    periodic T label w (Word.list n v)) u)
  exact (empirical_sum T label w n f).unique (conditional_sum (digits n)
    (Word.total st n).summable (fun _ => (st.2.1 _).1) (Word.summable_entropy h n).hasSum)

end StationaryWords
