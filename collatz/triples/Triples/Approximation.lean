module

public import Triples.Boxes
public import Triples.Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward approximation by pure triplings (Section 6)

Normalize the aligned path by a fixed power of two. At the final time
take its integer part exactly and work backwards by integer division
by three. The resulting sequence has carries in {0,1,2}. One unit
of normalized error suffices at every earlier time.
-/

@[expose] public section
namespace Collatz.Triples

/-- The factor 805 is applied before removal of any low columns. -/
def scaled (x s : ℕ → ℕ) (i : ℕ) : ℤ := 805 * (aligned x s i : ℤ)

/-- A signed error bound in original column units. -/
def Approx (z y : ℤ) (B : ℕ) : Prop :=
  z - 2^B ≤ 2^B*y ∧ 2^B*y ≤ z + 2^B

/-- A backward step contracts the old error by three. The two
possible extra units of division error fit into the remaining room. -/
private theorem backward_error {z z' y y' D : ℤ} {B : ℕ}
    (step : z' = 3*z+D) (lo : 0 ≤ D) (hi : D ≤ 2^B)
    (carry : TripleStep y y') (next : Approx z' y' B) : Approx z y B := by
  have pos : (0 : ℤ) < 2^B := by positivity
  unfold TripleStep at carry
  have a := mul_le_mul_of_nonneg_left carry.1 pos.le
  have b := mul_le_mul_of_nonneg_left (show y' ≤ 3*y+2 by omega) pos.le
  unfold Approx at *
  constructor <;> linarith

/-- Integer division from the endpoint gives one simultaneous
approximation, including the prescribed mark in the final row. -/
theorem Diagram.approximate {x s : ℕ → ℕ} {T B : ℕ} (p : Diagram x s T)
    (margin : s T+10 ≤ B) :
    ∃ y : ℕ → ℤ, y T = upper (scaled x s T) B ∧
      (∀ i < T, TripleStep (y i) (y (i+1))) ∧
      ∀ i ≤ T, Approx (scaled x s i) (y i) B := by
  let z := upper (scaled x s T) B
  let y := fun i => z / 3^(T-i)
  have last : y T = z := by simp [y]
  have carry : ∀ i < T, TripleStep (y i) (y (i+1)) := by
    intro i hi
    have e : y i = y (i+1) / 3 := by
      unfold y
      rw [Int.ediv_ediv_of_nonneg (by positivity),← pow_succ,
        show T-(i+1)+1 = T-i by omega]
    rw [e,TripleStep]
    omega
  refine ⟨y,last,carry,?_⟩
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    have e := (Int.ediv_eq_iff_of_pos (by positivity : (0 : ℤ) < 2^B)
      (x := scaled x s T) (y := z)).mp rfl
    rw [last,Approx]
    constructor <;> linarith
  | of_succ i hi ih =>
    have le := p.mono i T hi.le le_rfl
    have bound : 805*(2 : ℤ)^(s i) ≤ 2^B := by
      apply le_trans _ (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : s i + 10 ≤ B))
      rw [pow_add,mul_comm]
      exact mul_le_mul_of_nonneg_left (by decide) (by positivity)
    apply backward_error _ (by positivity) bound (carry i hi) ih
    rw [scaled,scaled,p.step i hi]
    push_cast
    ring

end Collatz.Triples
