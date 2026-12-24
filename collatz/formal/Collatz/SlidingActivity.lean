module

public import Collatz.TritStream
public import Collatz.MaskedHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Summing entropy gains over sliding windows

Sum the first-trit estimate over all possible window starts.
Monotonicity bounds the overlapping charges by K times the final
information. At most K trailing positions need a crude estimate.
-/

@[expose] public section
noncomputable section
namespace TritStream
open Information StationaryWords Filter Topology Real Finset

/-- A deterministic telescoping estimate for arbitrary real sequences. -/
theorem overlap {F R : ℕ → ℝ} (f : F 0 = 0) (r : R 0 = 0) (mono : Monotone R)
    {N K : ℕ} (fit : K ≤ N) {ε M : ℝ} (hm : 0 ≤ M)
    (step : ∀ i, F (i + 1) - F i ≤ 3)
    (window : ∀ i, i + K ≤ N → F (i + 1) - F i ≤ ε + M * (R (i + K) - R i)) :
    F N ≤ ε * ↑(N - K : ℕ) + (M * K) * R N + 3 * K := by
  let d := N - K
  have eq : d + K = N := Nat.sub_add_cancel fit
  have cost : (∑ i ∈ range d, (R (i + K) - R i)) ≤ K * R N := by
    have exchange := sum_range_add R d K
    rw [Nat.add_comm d K, sum_range_add] at exchange
    have low := sum_nonneg (s := range K) (f := R) fun i _ => r.ge.trans (mono (Nat.zero_le i))
    have top := sum_le_sum (s := range K) (f := fun i => R (d + i)) (g := fun _ => R N)
      fun i hi => mono (by have := mem_range.mp hi; omega)
    rw [sum_const, card_range, nsmul_eq_mul] at top
    simp only [sum_sub_distrib, Nat.add_comm _ K]
    linarith
  have body := sum_le_sum (s := range d) fun i hi =>
    window i (by have := mem_range.mp hi; omega)
  rw [sum_range_sub, f, sub_zero, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum] at body
  have tail := sum_le_sum (s := range K) (f := fun i => F (d + (i + 1)) - F (d + i))
    (g := fun _ => (3 : ℝ)) fun i _ => step (d + i)
  rw [sum_range_sub (fun i => F (d + i)), eq, Nat.add_zero, sum_const, card_range,
      nsmul_eq_mul] at tail
  change F N ≤ ε * d + _ + _
  linarith [mul_le_mul_of_nonneg_left cost hm]

/-- At most three nats per position suffice on the unfinished end. -/
theorem crude {X I : Type} [DecidableEq I] (s : Sample X) (e : X → I) (z : X → ZMod 3) :
    s.after e z ≤ 3 := by
  have t := (s.weights e).mul_right 3
  rw [one_mul] at t
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_left
    (FiniteEntropy.trit_cap (s.cond_pos e z i)) (s.weight_pos e i)) (s.chain e z) t

/-- The window and the stationary trits at the shifted origin are
equivalent given the actual gap prefix. The prefix also determines
the coarser history used by the addition inequality. -/
def Shifted {X I : Type} [DecidableEq I] (s : Sample X) (p : Law)
    (d : X → I) (y w : X → ℕ) (i K : ℕ) : Prop :=
  ∃ (J : Type) (_ : DecidableEq J) (past : X → J) (v : X → ZMod (3 ^ K)),
    Knows past (hist d y w i) ∧ ObservedEntropy.dist v s.p = digitLaw p K ∧
    (∀ x z, past x = past z →
      (block i K (y x + w x) = block i K (y z + w z) ↔ v x = v z)) ∧
    K * rate Word.joint p - residual p K ≤ s.after past v

/-- Raw output entropy observed through position i given d. -/
def output {X I : Type} [DecidableEq I] (s : Sample X) (d : X → I) (z : X → ℕ) (i : ℕ) :=
  s.H (side d z i) - s.H d

/-- Revealing more low output trits cannot decrease the information beyond the side data. -/
theorem output_mono {X I : Type} [DecidableEq I] (s : Sample X) (d : X → I) (z : X → ℕ) :
    Monotone (output s d z) := by
  intro i j h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  apply sub_le_sub _ le_rfl
  apply s.mono
  intro x y e
  simp only [side, Prod.mk.injEq, split] at e ⊢
  tauto

/-- If the trit rate is deficient, information in w given y can be
charged at arbitrarily small cost per position. The added output term
pays for conditioning each window on the true gap prefix. -/
theorem sliding_activity {p : Law} (hp : p ∈ domain) (ext : Extreme domain p)
    (deficit : tritRate p < log 3) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∃ M L : ℝ, 0 < M ∧ 0 < L ∧ ∀ {X I : Type} [DecidableEq I]
      (s : Sample X) (d : X → I) (y w : X → ℕ) (N : ℕ), K ≤ N →
      (∀ i, i + K ≤ N → Shifted s p d y w i K) →
      choices d y w s N ≤ (ε - L * tritRate p) * ↑(N - K : ℕ) +
        (M * account d y w s N + L * output s d (y + w) N) + 3 * K := by
  -- Reserve part of the deficit before choosing a common window length.
  let δ := (log 3 - tritRate p) / 2
  have hd : 0 < δ := by unfold δ; linarith
  have gap : tritRate p + δ < log 3 := by unfold δ; linarith
  have lim := ((excess_limit hp ext).add ((blocks.limit hp).sub_const
    (rate residual p))).const_mul (3 / δ)
  rw [sub_self, add_zero, mul_zero] at lim
  obtain ⟨K, hk, small⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually_lt_const (half_pos he))).exists
  have : NeZero K := ⟨hk.ne'⟩
  have pk : (0 : ℝ) < K := Nat.cast_pos.mpr hk
  let L : ℝ := 3 / (K * δ)
  have pl : 0 < L := by unfold L; positivity
  have tiny : L * (excessMean p K + residual p K - K * rate residual p) < ε / 2 := by
    convert small using 1
    unfold L
    field_simp
    ring
  obtain ⟨M, hm, act⟩ := Sample.conditional_activity (tag K) gap hd (half_pos he)
  refine ⟨K, hk, M * K, L * K, mul_pos hm pk, mul_pos pl pk, ?_⟩
  intro X I _ s d y w N fit shifted
  -- Combine the two monotone accounts so each window is charged to one increment.
  let R (i : ℕ) := M * account d y w s i + L * output s d (y + w) i
  have start := starts d y w s
  have zero : R 0 = 0 := by
    have eq : s.H (side d (y + w) 0) = s.H d := by
      apply le_antisymm <;> apply s.mono <;> intro x z h <;> simpa [side, low, Nat.mod_one] using h
    simp [R, start.2, output, eq]
  have mono : Monotone R := fun _ _ h => add_le_add
    (mul_le_mul_of_nonneg_left (increasing d y w s h) hm.le)
    (mul_le_mul_of_nonneg_left (output_mono s d (y + w) h) pl.le)
  rw [show M * K * account d y w s N + L * K * output s d (y + w) N = 1 * K * R N by unfold R; ring]
  apply overlap start.1 zero mono fit zero_le_one
  · intro i
    exact (choice_step d y w s i).trans (crude s _ _)
  intro i hi
  -- Identify the shifted word before applying the conditional estimate at this start.
  obtain ⟨J, inst, past, v, known, marg, same, lower⟩ := shifted i hi
  obtain ⟨E, le, sum⟩ := s.conditional_excess _ past known _ v marg same
  have a := act s (hist d y w i) (fun x => block i K (y x)) (fun x => block i K (w x))
    (fun x => block i K (y x + w x)) (carry i K) (addition d y w i K) E sum
  simp only [first] at a
  apply (choice_step d y w s i).trans (a.trans _)
  have c := side_step d (y + w) s (hist d y w i) i K (sum_known d y w i)
  simp only [Pi.add_apply] at c
  have z := mul_le_mul_of_nonneg_left le pl.le
  have u := mul_le_mul_of_nonneg_left lower pl.le
  have b := mul_le_mul_of_nonneg_left (account_step d y w s i K).2 hm.le
  unfold R output tritRate
  change ε / 2 + L * E + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left c pl.le]

end TritStream
