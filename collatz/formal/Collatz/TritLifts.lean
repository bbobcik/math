module

public import Collatz.BlockReward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform lifts of a ternary residue

Uniform higher trits above an arbitrary unit. The low representative
need not be canonical. A fixed legal list transports uniform lifts to
uniform lifts because its time multiplier is invertible.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset StationaryWords GapBias

/-- Add higher trits above the first unit digit. -/
def raiseUnit (x : Root) (a : ℕ) : Root := ⟨x.val + 3 * a, by have := x.property; omega⟩

/-- Partition a complete finite quotient by a lower prefix. -/
theorem split_sum (m n : ℕ) (f : ℕ → ℝ) :
    ∑ y : ZMod (3 ^ (m + n)), f y.val =
      ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ n), f (a.val + 3 ^ m * b.val) := by
  let g (z : ZMod (3 ^ m) × ZMod (3 ^ n)) : ZMod (3 ^ (m + n)) :=
    ↑(z.1.val + 3 ^ m * z.2.val)
  have eq (z) : (g z).val = z.1.val + 3 ^ m * z.2.val := by
    apply ZMod.val_natCast_of_lt
    rw [pow_add]
    have h := Nat.mul_le_mul_left (3 ^ m) (ZMod.val_lt z.2)
    rw [Nat.mul_succ] at h
    exact (Nat.add_lt_add_right (ZMod.val_lt z.1) _).trans_le (by rwa [Nat.add_comm])
  have inj : Function.Injective g := by
    intro x y h
    have e := congrArg ZMod.val h
    rw [eq, eq] at e
    have low := congrArg (· % 3 ^ m) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at low
    rw [low] at e
    exact Prod.ext (ZMod.val_injective _ low) (ZMod.val_injective _
      (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel e)))
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, pow_add]⟩)
  rw [← Equiv.sum_comp e (fun y => f y.val), Fintype.sum_prod_type]
  simp only [e, Equiv.ofBijective_apply, eq]

/-- Sum over all continuations of a given low unit. -/
def lifts (n : ℕ) (x : Root) (f : Root → ℝ) :=
  ∑ y : ZMod (3 ^ n), f (raiseUnit x y.val)

/-- Enumerate lifts in two stages by separating the lower m and upper n free trits. -/
theorem split_lifts (m n : ℕ) (x : Root) (f : Root → ℝ) :
    lifts (m + n) x f = ∑ a : ZMod (3 ^ m),
      ∑ b : ZMod (3 ^ n), f (raiseUnit (raiseUnit x a.val) (3 ^ m * b.val)) := by
  unfold lifts
  rw [split_sum m n (fun i => f (raiseUnit x i))]
  simp only [raiseUnit, mul_add, add_assoc]

/-- Above the first trit, adding a fixed multiple of the modulus
does not change any observation at precision n+1. -/
def Local (n : ℕ) (f : Root → ℝ) :=
  ∀ x y : Root, x.val ≡ y.val [MOD 3 ^ (n + 1)] → f x = f y

/-- An invertible affine change of the free trits preserves the sum of a local test. -/
theorem affine_lifts {n : ℕ} {f : Root → ℝ} (hf : Local n f) (x : Root) (k : ℕ) :
    (∑ y : ZMod (3 ^ n), f (raiseUnit x (2 ^ k * y.val))) = lifts n x f := by
  let g (y : ZMod (3 ^ n)) : ZMod (3 ^ n) := ↑(2 ^ k * y.val)
  have inj : Function.Injective g := by
    intro a b h
    have t := Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_left n).pow_right k)
      ((ZMod.natCast_eq_natCast_iff ..).mp h)
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr t
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  unfold lifts
  rw [← Equiv.sum_comp e (fun y => f (raiseUnit x y.val))]
  apply sum_congr rfl
  intro y _
  apply hf
  rw [pow_succ']
  exact (((ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val (g y)).symm).mul_left'
      3).add_left _

namespace Rule
variable {m K n : ℕ} (R : Rule m K)

/-- Express the endpoint of a menu word by clearing the powers in its affine equation. -/
theorem action (x : Root) {w : Word m} (hw : w ∈ R.menu x) :
    2 ^ cost (Word.list m w).reverse * x.val = bias (Word.list m w).reverse +
      3 ^ m * (R.start x w).stop.val := by
  have t := (R.start x w).path.affine
  rwa [R.list_start x hw, Word.length] at t

/-- After a fixed list, equality loses exactly the consumed precision. -/
theorem jump_local {f : Root → ℝ} (hf : Local n f) : Local (m + n) (R.jump f) := by
  intro x y e
  have same := R.local_menu x y (e.of_dvd (pow_dvd_pow _ (by omega)))
  unfold jump draw FiniteMean.uniform
  rw [← same]
  congr 1
  apply sum_congr rfl
  intro w hw
  apply hf
  have t := e.mul_left (2 ^ cost (Word.list m w).reverse)
  rw [R.action x hw, R.action y (same ▸ hw), Nat.add_assoc, pow_add] at t
  exact Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_left_cancel' _ t)

/-- Changing only trits above the local precision preserves the root class. -/
theorem raised (x : Root) (a : ℕ) :
    (raiseUnit x (3 ^ m * a)).val ≡ x.val [MOD 3 ^ (m + 1)] := by
  change x.val + 3 * (3 ^ m * a) ≡ x.val [MOD 3 ^ (m + 1)]
  rw [← mul_assoc, pow_succ']
  exact Nat.add_mul_mod_self_left ..

/-- Conditional on the trits used to choose the menu, all remaining
digits pass to the endpoint by a permutation. -/
theorem jump_lifts {f : Root → ℝ} (hf : Local n f) (cap : ∀ x, lifts n x f ≤ (3 : ℝ) ^ n)
    (x : Root) : (∑ b : ZMod (3 ^ n), R.jump f (raiseUnit x (3 ^ m * b.val))) ≤ (3 : ℝ) ^ n := by
  let y (b : ZMod (3 ^ n)) := raiseUnit x (3 ^ m * b.val)
  -- The choice sees only the low digits. Varying the lift preserves the entire menu.
  have same (b) : R.menu (y b) = R.menu x := R.local_menu _ _ (raised x _)
  have eq (b) (w : Word m) (hw : w ∈ R.menu x) :
      (R.start (y b) w).stop =
        raiseUnit (R.start x w).stop (2 ^ cost (Word.list m w).reverse * b.val) := by
    have e := R.action (y b) (w := w) (by rwa [same])
    apply Subtype.ext
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3 : ℕ) ^ m)
    apply Nat.add_left_cancel (n := bias (Word.list m w).reverse)
    rw [← e]
    unfold y raiseUnit
    dsimp only
    rw [mul_add, R.action x hw]
    ring
  change ∑ b, R.jump f (y b) ≤ _
  unfold jump draw FiniteMean.uniform
  simp_rw [same, div_eq_mul_inv]
  rw [← sum_mul, sum_comm, ← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (R.nonempty
      x))),
    mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro w hw
  simp_rw [fun b => eq b w hw]
  rw [affine_lifts hf]
  exact cap _

end Rule
end Collatz.InverseTree
