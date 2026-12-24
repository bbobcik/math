module

public import Collatz.SurpriseTail
public import Collatz.EntropyWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entropy gain at the start of a window

A pointwise bound on the entropy of the first trit of the added
word. It charges either information in the addition or excess surprise
of the output. The latter is evaluated against a single reference law
shared by every history at the same width.
-/

@[expose] public section
noncomputable section
namespace FiniteEntropy
open Real Finset

/-- Cross-entropy comparison on the support of a finite law. -/
theorem reference_entropy {X : Type*} [Fintype X] {p q : X → ℝ}
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (ref : ∀ i, 0 ≤ q i)
    (total : ∑ i, q i = 1) (support : ∀ i, 0 < p i → 0 < q i) :
    H p ≤ ∑ i, p i * -log (q i) := by
  have term (i : X) : negMulLog (p i) ≤ q i - p i + p i * -log (q i) := by
    rcases (pos i).eq_or_lt with h | h
    · simpa [← h] using ref i
    by_cases eq : p i = q i
    · simp [eq, negMulLog_def]
    have l := strict_loss h.le (support i h) eq
    unfold loss at l
    linarith
  have s := sum_le_sum (s := univ) (fun i _ => term i)
  rwa [sum_add_distrib, sum_sub_distrib, mass, total, sub_self, zero_add] at s

/-- Three nats is a convenient crude bound for a single trit. -/
theorem trit_cap {q : ZMod 3 → ℝ} (pos : ∀ i, 0 ≤ q i) : H q ≤ 3 := by
  have term (i : ZMod 3) : negMulLog (q i) ≤ 1 := by
    by_cases e : q i = 1
    · simp [e]
    have l := strict_loss (pos i) one_pos e
    unfold loss at l
    rw [log_one] at l
    linarith [pos i]
  simpa [H, ZMod.card] using sum_le_sum (s := univ) (fun i _ => term i)

/-- The coefficient of excess is independent of the compactness
constant. Only the coefficient of charge may grow arbitrarily with K. -/
theorem activity {K : ℕ} [NeZero K] (tag : ZMod (3 ^ K) →+* ZMod 3)
    {s δ B : ℝ} (gap : s + δ < log 3) (hd : 0 < δ) (hb : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : ZMod (3 ^ K) → ZMod (3 ^ K) → ℝ, Law p →
      ∀ E : ℝ, 0 ≤ E → H (row (shear p)) ≤ K * s + E →
      H (observe tag (col p)) ≤ B + (3 / (K * δ)) * E + M * charge p := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have deficit : (K : ℝ) * (s + δ) < log (Fintype.card (ZMod (3 ^ K))) := by
    rw [ZMod.card, Nat.cast_pow, log_pow]
    push_cast
    exact mul_lt_mul_of_pos_left gap hk
  -- Compactness gives one positive gain for all distributions with this deficit.
  obtain ⟨ξ, hx, gain⟩ := trit_gain tag deficit hb
  let L : ℝ := 3 / (K * δ)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L + 3 / ξ, by positivity, ?_⟩
  intro p h E he out
  have pay : 0 ≤ charge p := by
    rw [charge_eq]
    exact add_nonneg (info_nonneg h) (info_nonneg h.shearLaw)
  have cap := trit_cap (q := observe tag (col p)) (fun i =>
    sum_nonneg fun y _ => by split <;> simp [h.cols])
  change _ ≤ B + L * E + (L + 3 / ξ) * charge p
  have left := mul_nonneg hl.le he
  have small := mul_nonneg hl.le pay
  have right := mul_nonneg (show 0 ≤ 3 / ξ by positivity) pay
  by_cases active : B ≤ H (observe tag (col p))
  · by_cases low : H (row p) ≤ K * (s + δ)
    · have big : ξ ≤ charge p := by unfold charge; linarith [gain p h low active]
      have t := mul_le_mul_of_nonneg_left big (show 0 ≤ 3 / ξ by positivity)
      rw [div_mul_cancel₀ _ hx.ne'] at t
      linarith
    have big : (K : ℝ) * δ ≤ E + charge p := by
      unfold charge
      linarith [info_nonneg h, gain_floor h]
    have t := mul_le_mul_of_nonneg_left big hl.le
    rw [show L * (K * δ) = 3 from div_mul_cancel₀ _ (mul_pos hk hd).ne'] at t
    linarith
  linarith

end FiniteEntropy
