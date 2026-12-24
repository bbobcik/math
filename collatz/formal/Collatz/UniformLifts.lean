module

public import Collatz.QuarterSmoothing
public import Collatz.UniformEvent
import Mathlib.Tactic.Linarith

/-!
# Rare events among uniform lifts

A rare set of labels under an independent gap law misses almost all uniform lifts
of some fixed-length low prefix. The prefix may vary with precision.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open High TritStream Real Filter Topology Finset Collatz.GapBias

/-- Even a one-gap label has a nonzero first trit. -/
theorem unit_value {n : ℕ} (u : Word (n + 1)) : value u % 3 ≠ 0 := by
  intro h
  have eq := first_digits (n := n) (i := 1) u
  have zero : (↑(value u) : ZMod (3 ^ 1)) = 0 := by
    rw [← Nat.cast_zero (R := ZMod (3 ^ 1)), ZMod.natCast_eq_natCast_iff]
    exact h
  have e := (digits_spec 1 (front 1 n u) 0).mp (by rw [Nat.cast_zero, ← zero]; exact eq)
  generalize front 1 n u = v at e
  obtain ⟨g, w⟩ := v
  change Unit at w
  cases w
  simp [Word.list, bias, Nat.ModEq] at e

/-- Read the remaining digits as an element of the finite quotient. -/
def highDigits (l n : ℕ) (u : Word (n + l)) := block l n (value u)

/-- Reassemble the residue by shifting the high digits above the low l trits. -/
theorem assemble (l n : ℕ) (u : Word (n + l)) :
    lowerDigits l u + 3 ^ l * (highDigits l n u).val = value u := by
  have lt : value u < 3 ^ l * 3 ^ n := by
    rw [Nat.mul_comm, ← pow_add]
    exact ZMod.val_lt _
  unfold lowerDigits low highDigits block
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rwa [Nat.mul_comm])), Nat.mod_add_div]

end StationaryWords.Quarter

namespace StationaryWords.GeometricSource
open Quarter High TritStream Real Filter Topology Finset Collatz.GapBias
variable (G : GeometricSource)

/-- The extra entropy of a lift is the conditional entropy of its high digits. -/
theorem lift_entropy (l n : ℕ) :
    (G.sample (n + l)).after (lowerDigits l) (highDigits l n) =
      trits G.law (n + l) - trits G.law l := by
  unfold Information.Sample.after
  rw [G.lower_entropy]
  have h : (G.sample (n + l)).H (digits (n + l)) = trits G.law (n + l) :=
    (G.sample (n + l)).finite_label _
  rw [← h]
  congr 1
  apply le_antisymm <;> apply Information.Sample.mono <;> intro x y he
  · simp only [lowerDigits, highDigits, value, he]
  apply ZMod.val_injective
  change value x = value y
  rw [← assemble l n x, ← assemble l n y, (Prod.mk.inj he).1, (Prod.mk.inj he).2]

/-- A fixed low precision works for every longer event, provided
its probability under the digit law is small enough. -/
theorem rare_lifts (sum : Summable G.noise) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, ∀ bad : ℕ → Prop, ∀ [DecidablePred bad],
    ∀ v : ℝ, HasSum (fun u : Word (n + l) =>
      G.law (Word.list (n + l) u) * (if bad (value u) then 1 else 0)) v → v < ε / 4 →
    ∃ z : ℕ, z < 3 ^ l ∧ z % 3 ≠ 0 ∧
      (∑ y : ZMod (3 ^ n), if bad (z + 3 ^ l * y.val) then (1 : ℝ) else 0) / (3 : ℝ) ^ n < ε := by
  filter_upwards [G.smoothing sum (show 0 < ε / 4 by positivity), eventually_gt_atTop 0]
    with l small hl n bad dec v event hv
  -- Choose a prefix of positive mass before counting its uniform extensions.
  obtain ⟨z, live, cap⟩ := (G.sample (n + l)).rare_history (lowerDigits l) (highDigits l n)
    (fun z y => bad (z + 3 ^ l * y.val)) (v := v) (ε := ε)
    (by simp only [assemble]; exact event)
    (by rw [G.lift_entropy, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, log_pow]; linarith [small n])
  have ex : ∃ u : Word (n + l), lowerDigits l u = z := by
    by_contra! h
    simp [Information.Sample.weight, ObservedEntropy.dist, h] at live
  obtain ⟨u, rfl⟩ := ex
  refine ⟨lowerDigits l u, Nat.mod_lt _ (by positivity), ?_, ?_⟩
  · unfold lowerDigits low
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ hl.ne')]
    have unit : ∀ k : ℕ, 0 < k → ∀ w : Word k, value w % 3 ≠ 0 := by
      rintro (_ | k) hk w
      · omega
      exact unit_value w
    exact unit _ (by omega) u
  simpa only [ZMod.card, Nat.cast_pow, Nat.cast_ofNat] using cap

end StationaryWords.GeometricSource

namespace StationaryWords.Quarter
open High TritStream Real Filter Topology Finset Collatz.GapBias

/-- The extra entropy of a lift is the conditional entropy of its high digits. -/
theorem lift_entropy (l n : ℕ) :
    (sample (n + l)).after (lowerDigits l) (highDigits l n) =
      trits law (n + l) - trits law l :=
  source.lift_entropy l n

/-- A fixed low precision works for every longer event, provided
its probability under the digit law is small enough. -/
theorem rare_lifts {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, ∀ bad : ℕ → Prop, ∀ [DecidablePred bad],
    ∀ v : ℝ, HasSum (fun u : Word (n + l) =>
      law (Word.list (n + l) u) * (if bad (value u) then 1 else 0)) v → v < ε / 4 →
    ∃ z : ℕ, z < 3 ^ l ∧ z % 3 ≠ 0 ∧
      (∑ y : ZMod (3 ^ n), if bad (z + 3 ^ l * y.val) then (1 : ℝ) else 0) / (3 : ℝ) ^ n < ε :=
  source.rare_lifts noise_sum he

end StationaryWords.Quarter
