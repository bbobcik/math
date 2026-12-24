module

public import Collatz.HighBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent geometric gaps as a stationary source

A stationary product law with full support whose word surprise is
affine in length and time. The same strict entropy comparison gives
extremality for both the fair and the one-in-four gap distributions.
All logarithms are natural.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- The probability data and its two information prices. A gap of
index i costs i+1 ticks, so the surprise of that gap is base + slope*(i+1). -/
structure GeometricSource where
  /-- Cylinder probabilities indexed by finite gap lists. -/
  law : Law
  /-- Stationarity and integrability needed for the rate estimates. -/
  member : law ∈ domain
  /-- Every finite word has a well-defined logarithmic cost. -/
  positive : ∀ w, 0 < law w
  /-- Disjoint consecutive blocks are independent. -/
  append : ∀ u v, law (u ++ v) = law u * law v
  /-- Fixed contribution to the information per gap. -/
  base : ℝ
  /-- Additional information per tick of elapsed time. -/
  slope : ℝ
  /-- Word information depends only on the gap count and the elapsed time. -/
  surprise : ∀ m (u : Word m),
    -log (law (Word.list m u)) = m * base + Word.ticks m u * slope

namespace GeometricSource
variable (G : GeometricSource)

/-- Expected cost of using the geometric probabilities to predict a
word drawn from a different stationary law. -/
def price (p : Law) := G.base + mean p * G.slope

/-- Expected log loss against the product law adds over coordinates by stationarity. -/
theorem cross {p : Law} (hp : p ∈ domain) (n : ℕ) :
    HasSum (fun u => p (Word.list n u) * -log (G.law (Word.list n u))) (n * G.price p) := by
  have t := ((Word.total (stationary hp) n).mul_right (n * G.base)).add
    ((Word.total_cost hp n).mul_right G.slope)
  rw [show 1 * (n * G.base) + n * mean p * G.slope = n * G.price p by unfold price; ring] at t
  apply t.congr_fun
  intro u
  rw [G.surprise, mul_add, mul_assoc]

/-- Relative entropy of any length-n law against the geometric law.
Each summand includes the linear correction and is nonnegative. -/
theorem divergence {p : Law} (hp : p ∈ domain) (n : ℕ) :
    HasSum (fun u => FiniteEntropy.loss (p (Word.list n u)) (G.law (Word.list n u)))
      (n * G.price p - Word.joint p n) := by
  have t := (((Word.total (stationary G.member) n).sub (Word.total (stationary hp) n)).add
    (G.cross hp n)).sub (Word.summable_entropy hp n).hasSum
  rw [sub_self, zero_add] at t
  apply t.congr_fun
  intro u
  unfold FiniteEntropy.loss
  ring

/-- A single cylinder with changed mass forces a strict entropy-rate
loss, since stationarity bounds every block from below by its rate. -/
theorem rigidity {p : Law} (hp : p ∈ domain) :
    rate Word.joint p ≤ G.price p ∧ (rate Word.joint p = G.price p → p = G.law) := by
  have pos (v : List ℕ) : 0 ≤ FiniteEntropy.loss (p v) (G.law v) := by
    by_cases h : p v = G.law v
    · simp [FiniteEntropy.loss, h, negMulLog_def]
    exact (FiniteEntropy.strict_loss ((stationary hp).2.1 v).1 (G.positive v) h).le
  have le (n : ℕ) (u : Word n) : FiniteEntropy.loss (p (Word.list n u)) (G.law (Word.list n u)) ≤
      n * (G.price p - rate Word.joint p) := by
    apply (le_hasSum (G.divergence hp n) u (fun _ _ => pos _)).trans
    have low := increment_rate hp 0 n
    rw [Nat.add_zero] at low
    linarith [(residual_nonneg p hp 0).trans (residual_le p hp 0)]
  constructor
  · have t := (pos _).trans (le 1 (0, ()))
    rw [Nat.cast_one, one_mul] at t
    exact sub_nonneg.mp t
  intro eq
  funext v
  -- Every cylinder can be tested at the length of its defining word.
  have word (w : List ℕ) : ∃ u : Word w.length, Word.list w.length u = w := by
    induction w with
    | nil => exact ⟨(), rfl⟩
    | cons i w ih =>
      obtain ⟨u, h⟩ := ih
      exact ⟨(i, u), congrArg (List.cons i) h⟩
  obtain ⟨u, h⟩ := word v
  have t := le _ u
  rw [eq, sub_self, mul_zero, h] at t
  by_contra ne
  exact (FiniteEntropy.strict_loss ((stationary hp).2.1 v).1 (G.positive v) ne).not_ge t

/-- The mixture label costs only a bounded amount per word, hence
the geometric law must be extreme among finite-mean stationary laws. -/
theorem extreme : Extreme domain G.law := by
  intro p hp q hq t ht ht' mix
  let c := negMulLog t + negMulLog (1 - t)
  have tail : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have upper := (((joint_limit hp).const_mul t).add
    ((joint_limit hq).const_mul (1 - t))).add tail
  rw [add_zero] at upper
  have bound : G.price G.law ≤ t * rate Word.joint p + (1 - t) * rate Word.joint q := by
    apply ge_of_tendsto upper
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e := (ObservedEntropy.mix_bounds ht ht' (fun u : Word n => ((stationary hp).2.1 (Word.list
        n u)).1)
      (fun u : Word n => ((stationary hq).2.1 (Word.list n u)).1)
      (Word.total (stationary hp) n) (Word.total (stationary hq) n)
      (Word.summable_entropy G.member n).hasSum (Word.summable_entropy hp n).hasSum
      (Word.summable_entropy hq n).hasSum (fun u => mix (Word.list n u))).2
    have j : Word.joint G.law n = n * G.price G.law := by
      exact (Word.summable_entropy G.member n).hasSum.unique
        ((G.cross G.member n).congr_fun (fun _ => by rw [negMulLog_def]; ring))
    change Word.joint G.law n ≤ t * Word.joint p n + (1 - t) * Word.joint q n + c at e
    rw [j] at e
    have a := div_le_div_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) n)
    rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'), add_div, add_div,
      mul_div_assoc, mul_div_assoc (1 - t)] at a
  have eq : G.price G.law = t * G.price p + (1 - t) * G.price q := by
    unfold price
    rw [affine_mean _ G.member _ hp _ hq _ ht ht' mix]
    ring
  obtain ⟨a, b⟩ := ExtremeSelection.split_max ht ht'
    (sub_nonpos.mpr (G.rigidity hp).1) (sub_nonpos.mpr (G.rigidity hq).1)
    (by linarith [mul_le_mul_of_nonneg_left (G.rigidity hp).1 ht.le,
      mul_le_mul_of_nonneg_left (G.rigidity hq).1 (sub_nonneg.mpr ht'.le)])
  exact ((G.rigidity hp).2 (sub_eq_zero.mp a)).trans ((G.rigidity hq).2 (sub_eq_zero.mp b)).symm

end GeometricSource
end StationaryWords
