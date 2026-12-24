module

public import Collatz.SelectedPrediction
public import Collatz.CostTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlling large values of information

The mean positive excess of trit surprise above its asymptotic
rate is sublinear. Using the original trit law as the reference gives
one bound that works for every partition into histories.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- Only surprise above the expected rate can pay for windows with
larger than typical conditional entropy. -/
def excess (p : Law) (n : ℕ) (z : ZMod (3 ^ n)) :=
  max 0 (-log (digitLaw p n z) - n * tritRate p)

/-- Average the positive excess of digit surprise above the predicted linear growth. -/
def excessMean (p : Law) (n : ℕ) :=
  ∑ z, digitLaw p n z * excess p n z

variable {p : Law}

/-- Select exactly those words on which the excess is positive. -/
theorem excess_limit (hp : p ∈ domain) (ext : Extreme domain p) :
    Tendsto (fun n : ℕ => excessMean p n / n) atTop (𝓝 0) := by
  have st := stationary hp
  have self : Part p p := ⟨fun w => ⟨(st.2.1 w).1, le_rfl⟩, fun w => (st.2.2 w).2⟩
  let e (n : ℕ) (u : Word n) := (n : ℝ) * tritRate p < -log (digitLaw p n (digits n u))
  classical
  choose f h eq using fun n => restrict_words n p self (e n)
  apply (selected_trits hp ext h).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  -- Weight each selected word by the surprise of its observed residue.
  let g (u : Word n) := -log (digitLaw p n (digits n u))
  have mass : HasSum (fun u => f n (Word.list n u)) (f n []) := (h n).extensions n []
  have ok : Summable (fun u => f n (Word.list n u) * g u) := by
    have big := (ObservedEntropy.surprise (digits n) (Word.total st n).summable).summable
    have sum : Summable (fun u => p (Word.list n u) * g u) := by
      simpa only [g, digitLaw, mul_neg, neg_mul] using big
    apply Summable.of_nonneg_of_le _ _ sum
    · intro u
      have pr := ObservedEntropy.probability (digits n) (Word.total st n)
        (fun _ => (st.2.1 _).1) (digits n u)
      exact mul_nonneg ((h n).dom _).1 (neg_nonneg.mpr (log_nonpos pr.1 pr.2))
    intro u
    have pr := ObservedEntropy.probability (digits n) (Word.total st n)
      (fun _ => (st.2.1 _).1) (digits n u)
    exact mul_le_mul_of_nonneg_right ((h n).dom _).2 (neg_nonneg.mpr (log_nonpos pr.1 pr.2))
  have grouped := hasSum_sum (s := Finset.univ) fun z _ =>
    (ObservedEntropy.fiber (digits n) (Word.total st n).summable z).mul_right (excess p n z)
  have value : excessMean p n = (∑' u, f n (Word.list n u) * g u) -
      f n [] * (n * tritRate p) := by
    apply grouped.unique
    apply (ok.hasSum.sub (mass.mul_right _)).congr_fun
    intro u
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, eq]
    by_cases b : e n u
    · rw [ite_eq_left b, ite_eq_left b, excess, max_eq_right (sub_nonneg.mpr b.le)]
      unfold g
      ring
    rw [ite_eq_right b, ite_eq_right b, excess, max_eq_left (sub_nonpos.mpr (le_of_not_gt b))]
    ring
  rw [value, sub_div]
  unfold g
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

end StationaryWords
