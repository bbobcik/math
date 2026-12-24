module

public import Collatz.StationaryReader
public import Collatz.ExtremeEntropy
import Mathlib.Tactic.Linarith

/-!
# Reading the initial digits from future gaps

The ternary label determined by the next n gaps is also an
observation of the current state. A uniform bound on the chance
of any one word therefore gives a lower bound on residual entropy.
-/

@[expose] public section
noncomputable section
namespace FiniteMean
open Finset StationaryWords ObservedEntropy Real
variable {X Y : Type} {μ : Mean X}

/-- Any test that factors through a finite set has finite range. -/
theorem finite_test [Finite Y] (a : X → Y) (f : Y → ℝ) : Simple (fun x => f (a x)) :=
  (Set.finite_range f).subset (by rintro _ ⟨x, rfl⟩; exact ⟨a x, rfl⟩)

/-- Evaluate a finite test using its cell probabilities. -/
theorem Prob.cells [Fintype Y] [DecidableEq Y] (h : Prob μ) (a : X → Y) (f : Y → ℝ) :
    μ (fun x => f (a x)) =
      ∑ y, f y * μ (fun x => if a x = y then 1 else 0) := by
  let g (y : Y) (x : X) := f y * (if a x = y then 1 else 0)
  have e : (fun x => f (a x)) = fun x => ∑ y, g y x := by
    funext x
    simp [g, mul_ite]
  rw [e, h.sum _ (a := g) (fun y => (constant _).mul (indicator _))]
  exact sum_congr rfl fun y _ => h.scale _ (indicator _)

namespace Reader
variable {B : ℕ} (R : Reader X B) (z : X → ℕ)

/-- Every realizable word determines the current low trits. -/
def Rooted := ∀ n (w : Word n) x, 0 < R.chance (Word.list n w) x →
    (z x : ZMod (3 ^ n)) = digits n w

/-- Distinct words of one length describe disjoint events, even for a partial list. -/
theorem chance_total (n : ℕ) (x : X) (s : Finset (Word n)) :
    ∑ w ∈ s, R.chance (Word.list n w) x ≤ 1 := by
  classical
  rw [← sum_image (f := fun w => R.chance w x) (Word.list_injective n).injOn]
  have eq : ∑ w ∈ alphabet B n, R.chance w x = 1 := by
    exact (congrFun (R.forget n (constant 1)) x).trans
      ((R.iterate (point x) n).const 1)
  apply le_trans _ eq.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (s.image (Word.list n)) ∩ alphabet B n)
    (inter_subset_right) (fun w _ _ => (R.chance_bounds w x).1))
  apply le_of_eq
  symm
  apply sum_subset inter_subset_left
  intro w hw hn
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
  have t : Word.list n v ∉ alphabet B n := fun a => hn (mem_inter.mpr ⟨mem_image_of_mem _ hv, a⟩)
  simp only [mem_alphabet, Word.length, true_and, not_forall, not_lt] at t
  obtain ⟨j, hj, b⟩ := t
  rw [R.absent _ j hj b]

/-- The state residue and observed digit law have exactly the same masses. -/
theorem digits_mass (h : R.Fixed μ) (root : R.Rooted z) (n : ℕ) (y : ZMod (3 ^ n)) :
    digitLaw (R.law μ) n y = μ (fun x => if (z x : ZMod (3 ^ n)) = y then 1 else 0) := by
  classical
  have total := Word.total (R.restricted h).law n
  let a := fun x => (z x : ZMod (3 ^ n))
  -- Compare one residue at a time. Equality follows because both distributions total one.
  have le (b : ZMod (3 ^ n)) : digitLaw (R.law μ) n b ≤
      μ (fun x => if a x = b then 1 else 0) := by
    apply hasSum_le_of_sum_le (fiber (digits n) total.summable b)
    intro s
    rw [← sum_filter]
    unfold law
    rw [← h.1.sum _ (a := fun w => R.chance (Word.list n w)) (fun _ => R.simple_chance _)]
    apply h.1.mono (simple_sum _ (fun w => R.simple_chance (Word.list n w))) (indicator _)
    intro x
    split
    · exact R.chance_total n x _
    rename_i ne
    apply sum_nonpos
    intro w hw
    exact le_of_not_gt fun p => ne ((root n w x p).trans (mem_filter.mp hw).2)
  have one : ∑ b, μ (fun x => if a x = b then 1 else 0) = 1 := by
    simpa [h.1.const] using (h.1.cells a (fun _ => 1)).symm
  exact (sum_eq_sum_iff_of_le (s := univ) (fun b _ => le b)).mp
    (((hasSum_fintype _).unique (total_dist (digits n) total)).trans one.symm) y (mem_univ _)

/-- Charge surprise remaining after the current residue is known. -/
theorem residual_floor (h : R.Fixed μ) (root : R.Rooted z) {n : ℕ} {a : ℝ}
    (cap : ∀ (w : Word n) x, R.chance (Word.list n w) x ≤ exp (-a)) :
    a ≤ residual (R.law μ) n := by
  have hp : R.law μ ∈ domain := ⟨_, R.bounded h⟩
  have total := Word.total (stationary hp) n
  have le (w : Word n) :
      R.law μ (Word.list n w) ≤ exp (-a) * digitLaw (R.law μ) n (digits n w) := by
    rw [R.digits_mass z h root, ← h.1.scale _ (indicator _)]
    apply h.1.mono (R.simple_chance _) ((constant _).mul (indicator _))
    intro x
    split
    · rw [mul_one]; exact cap w x
    rename_i ne
    rw [mul_zero]
    exact le_of_not_gt fun p => ne (root n w x p)
  unfold StationaryWords.residual
  apply le_sub_iff_add_le.mpr
  have t := total.mul_left a
  rw [mul_one] at t
  apply hasSum_le _ (t.add (ObservedEntropy.surprise (digits n) total.summable))
    (Word.summable_entropy hp n).hasSum
  intro w
  rcases ((stationary hp).2.1 (Word.list n w)).1.eq_or_lt with zero | live
  · simp [← zero]
  have pos := live.trans_le (le w)
  have v := log_le_log live (le w)
  rw [log_mul (exp_pos _).ne' (pos_of_mul_pos_right pos (exp_pos _).le).ne', log_exp] at v
  rw [negMulLog_def]
  unfold digitLaw at v
  linarith [mul_le_mul_of_nonneg_left v live.le]

end Reader
end FiniteMean
