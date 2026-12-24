module

public import Collatz.DigitAddition
public import Collatz.SignalDecay
public import Collatz.ShiftedWindow
import Mathlib.Tactic.Linarith

/-!
# Smoothing for geometric gaps of mean four

The signal at a fixed trit only needs
one word ending just beyond that trit. Splitting this word gives
the independent inputs used in the contraction estimate.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open High Information Real TritStream Filter Topology Finset

/-- The low i trits form the history available before predicting the next digit. -/
def lowerDigits {n : ℕ} (i : ℕ) (u : Word n) := low i (value u)

/-- Read the trit in position i, numbering from zero at the least significant end. -/
def digit {n : ℕ} (i : ℕ) (u : Word n) : ZMod 3 := block i 1 (value u)

end StationaryWords.Quarter

namespace StationaryWords.GeometricSource
open Quarter High Information Real TritStream Filter Topology Finset
variable (G : GeometricSource)

/-- Expected signal of trit i of the ternary series given the first i digits. -/
def noise (i : ℕ) := (G.sample (1 + i)).strength (lowerDigits i) (digit i)

/-- Align the sample length with the number of digits needed for this prediction. -/
theorem at_length (n i : ℕ) (h : n = 1 + i) :
    G.noise i = (G.sample n).strength (lowerDigits i) (digit i) := by subst n; rfl

/-- Condition on enough prefix and suffix data to fix the carry and factor the signal. -/
theorem contraction (m i : ℕ) : G.noise (m + i) ≤ G.factor m i * G.noise i := by
  let n := 1 + i
  let u := paired G.member m n
  let e := fun x : Word m × Word n => low (m + i) (whole x)
  let a := fun x : Word m × Word n => (block (m + i) 1 (whole x) : ZMod 3)
  have ind (x : Word m) (y : Word n) : u.p (x, y) = (G.sample m).p x * (G.sample n).p y := by
    change G.law (Word.list (n + m) (Word.join m n (x, y))) = G.law _ * G.law _
    rw [Word.list_join, G.append]
  have h : G.noise (m + i) = u.strength e a := by
    rw [G.at_length (n + m) _ (by unfold n; omega)]
    exact ((G.sample (n + m)).strength_change (lowerDigits (m + i)) (digit (m + i)) u
      (Word.join m n) (fun _ => rfl) e a (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)).symm
  -- The finer context recovers the observed low digits before the two signals are combined.
  have sub : ∃ r : (ℕ × ℕ) × ℕ → ℕ, ∀ x : Word m × Word n, r (context i x) = e x := by
    classical
    refine ⟨fun z => if h : ∃ x : Word m × Word n, context i x = z then e h.choose else 0, ?_⟩
    intro x
    dsimp only
    split
    · rename_i h
      exact known i (by unfold n; omega) _ x h.choose_spec
    · rename_i h; exact (h ⟨x, rfl⟩).elim
  obtain ⟨r, hr⟩ := sub
  rw [h]
  refine (u.strength_refine e a (context i) r hr).trans ?_
  have eq := (G.sample m).strength_product (G.sample n) u ind (record (m + i)) (lowerDigits i)
    (nextTrit (m + i)) (digit i)
  apply le_of_eq
  refine Eq.trans ?_ eq
  exact u.strength_change (context i) (fun z => nextTrit (m + i) z.1 + digit i z.2)
    u (Equiv.refl _) (fun _ => rfl) (context i) a (fun _ _ => Iff.rfl)
    (partition i (by unfold n; omega))

/-- The sample has the specified word law at its own length. -/
theorem realizes (n : ℕ) : Realizes (G.sample n) G.law (fun w : Word n => w) := by
  funext u
  simp [ObservedEntropy.dist, sample]

/-- At every longer precision the lower trits retain their original law. -/
theorem lower_entropy (i n : ℕ) :
    (G.sample (n + i)).H (lowerDigits i) = trits G.law i := by
  let a := fun x : Word (n + i) => digits i (front i n x)
  have h : (G.sample (n + i)).H a = trits G.law i := by
    rw [Sample.finite_label, ((Realizes.split (m := i) (n := n) G.member (G.realizes (n +
        i))).1.trits)]
    rfl
  have eq (x : Word (n + i)) : lowerDigits i x = (a x).val := by
    unfold a
    rw [← first_digits, ZMod.val_natCast]
    rfl
  rw [← h]
  apply le_antisymm <;> apply Sample.mono <;> intro x y he
  · rw [eq, eq, he]
  rw [eq, eq] at he
  exact ZMod.val_injective _ he

/-- Charge the deficit from one uniform trit to the remaining squared signal. -/
theorem digit_price (i : ℕ) :
    log 3 - (trits G.law (1 + i) - trits G.law i) ≤ 2 * G.noise i := by
  have h := ((G.sample (1 + i)).strength_price (lowerDigits i) (digit i)).2
  have eq : (G.sample (1 + i)).H (fun x => (lowerDigits i x, digit i x)) =
      (G.sample (1 + i)).H (lowerDigits (1 + i)) := by
    apply le_antisymm <;> apply Sample.mono <;> intro x y he <;>
      simpa only [lowerDigits, digit, Prod.mk.injEq, show 1 + i = i + 1 by omega,
        TritStream.split i 1] using he
  unfold Sample.after at h
  rw [eq, G.lower_entropy i 1] at h
  have full : (G.sample (1 + i)).H (lowerDigits (1 + i)) = trits G.law (1 + i) := by
    generalize 1 + i = n
    have ident : lowerDigits n = fun w : Word n => (digits n w).val := by
      funext w; exact Nat.mod_eq_of_lt (ZMod.val_lt _)
    rw [ident]
    have et : (G.sample n).H (digits n) = trits G.law n := (G.sample n).finite_label _
    rw [← et]
    apply le_antisymm <;> apply Sample.mono <;> intro x y he
    · exact congrArg ZMod.val he
    exact ZMod.val_injective _ he
  rw [full] at h
  exact h

/-- After a fixed number of low trits the remaining entropy deficit
is arbitrarily small, uniformly in the length of the continuation. -/
theorem smoothing (noise_sum : Summable G.noise) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, n * log 3 - (trits G.law (n + l) - trits G.law l) < ε := by
  filter_upwards [(tendsto_sum_nat_add G.noise).eventually (gt_mem_nhds (half_pos he))]
    with l hl n
  have h := sum_le_sum (s := range n) fun i _ => G.digit_price (i + l)
  simp_rw [← Nat.add_assoc, Nat.add_comm 1] at h
  rw [sum_sub_distrib, sum_range_sub (fun i => trits G.law (i + l)), zero_add,
    sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h
  refine h.trans_lt ?_
  -- Discard the fixed prefix and bound every finite sum by the same infinite tail.
  have cap := (summable_nat_add_iff l).mpr noise_sum
  have bound : ∑ i ∈ range n, G.noise (i + l) ≤ ∑' i,
      G.noise (i + l) := cap.sum_le_tsum (range n) (fun i _ =>
    ((G.sample (1 + (i + l))).strength_bounds (lowerDigits (i + l)) (digit (i + l))).1)
  linarith

end StationaryWords.GeometricSource

namespace StationaryWords.Quarter
open High Information Real TritStream Filter Topology Finset

/-- Expected signal of trit i of the ternary series given the first i digits. -/
def noise (i : ℕ) := (sample (1 + i)).strength (lowerDigits i) (digit i)

/-- Align the sample length with the number of digits needed for this prediction. -/
theorem at_length (n i : ℕ) (h : n = 1 + i) :
    noise i = (sample n).strength (lowerDigits i) (digit i) :=
  source.at_length n i h

/-- Condition on enough prefix and suffix data to fix the carry and factor the signal. -/
theorem contraction (m i : ℕ) : noise (m + i) ≤ factor m i * noise i :=
  source.contraction m i

/-- The full entropy deficit is summable, without an external mixing assumption. -/
theorem noise_sum : Summable noise := by
  apply TritPrice.smoothing (e := factor) _ _ _ _ contraction budget
  · intro i; exact ((sample (1 + i)).strength_bounds (lowerDigits i) (digit i)).1
  · exact ((sample (1 + 0)).strength_bounds (lowerDigits 0) (digit 0)).2
  · intro m i; exact ((sample m).strength_bounds (record (m + i)) (nextTrit (m + i))).1
  intro m i; exact ((sample m).strength_bounds (record (m + i)) (nextTrit (m + i))).2

/-- The sample has the specified word law at its own length. -/
theorem realizes (n : ℕ) : Realizes (sample n) law (fun w : Word n => w) :=
  source.realizes n

/-- At every longer precision the lower trits retain their original law. -/
theorem lower_entropy (i n : ℕ) :
    (sample (n + i)).H (lowerDigits i) = trits law i :=
  source.lower_entropy i n

/-- Charge the deficit from one uniform trit to the remaining squared signal. -/
theorem digit_price (i : ℕ) :
    log 3 - (trits law (1 + i) - trits law i) ≤ 2 * noise i :=
  source.digit_price i

/-- After a fixed number of low trits the remaining entropy deficit
is arbitrarily small, uniformly in the length of the continuation. -/
theorem smoothing {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, n * log 3 - (trits law (n + l) - trits law l) < ε :=
  source.smoothing noise_sum he

end StationaryWords.Quarter
