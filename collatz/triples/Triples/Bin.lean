module

public import Triples.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalizing a positive magnitude (Appendix A)

Height is the binary length of the magnitude, regardless of sign.
The lower bound on the magnitude is needed for charge and transport,
but not to assign a bin to a positive destination.
-/

@[expose] public section
namespace Collatz.Triples.Grid

/-- Bit length of a positive magnitude. The range proof below uses positivity to
exclude the exceptional input zero. -/
def height (a : ℕ) := a.log2+1
/-- Normalize by the next power of two and round down on the grid of scale S. This
keeps only the leading digits of a large magnitude. -/
def index (d : Grid) (a : ℕ) := a*d.scale / 2^height a

/-- The two inequalities characterizing the bit length. -/
theorem height_spec {a : ℕ} (p : 0 < a) :
    a < 2^height a ∧ 2^height a ≤ 2*a := by
  refine ⟨Nat.lt_log2_self,?_⟩
  rw [height,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le p.ne')

/-- Cross-multiplied endpoints of the bin. The strict right inequality assigns an
exact boundary point to the bin on its right. -/
theorem bin_spec (d : Grid) (a : ℕ) :
    d.index a * 2^height a ≤ a*d.scale ∧
    a*d.scale < (d.index a+1)*2^height a :=
  ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)⟩

/-- Doubling the lower endpoint restores the full scale, with no rounding error. -/
theorem half_eq (d : Grid) : 2*d.half = d.scale := by cases d <;> decide

/-- The scale can be cancelled in comparisons of normalized magnitudes. -/
theorem scale_pos (d : Grid) : 0 < d.scale := by unfold scale; positivity

/-- Every positive destination has a valid bin, even when it is too small to serve as
a source of a large edge. -/
theorem bin_range (d : Grid) {a : ℕ} (p : 0 < a) :
    d.half ≤ d.index a ∧ d.index a < d.scale := by
  obtain ⟨lt,le⟩ := height_spec p
  unfold index
  rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity)]
  constructor
  · have := Nat.mul_le_mul_left d.half le
    linarith only [this,congrArg (fun u => a*u) d.half_eq]
  · rw [Nat.mul_comm d.scale]
    exact Nat.mul_lt_mul_of_pos_right lt d.scale_pos

/-- The grid may be coarser than the enumeration cutoff. These
integer tests check the overlap in all seven cases. -/
theorem scale_room {d : Grid} {a : ℕ} (large : 2^(d.depth+1) ≤ a) :
    d.modulus ≤ 2^height a ∧ d.bits ≤ height a ∧
      (d.negative = true → d.k < height a) := by
  have cmp : d.depth+2 ≤ height a :=
    (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      (large.trans_lt (height_spec (lt_of_lt_of_le (by positivity) large)).1)
  have size : d.modulus ≤ 2^(d.depth+2) ∧ d.bits ≤ d.depth+2 ∧
      (d.negative = true → d.k < d.depth+2) := by cases d <;> decide
  exact ⟨size.1.trans (Nat.pow_le_pow_right (by decide) cmp),size.2.1.trans cmp,
    fun h => (size.2.2 h).trans_le cmp⟩

/-- A negative bin is open at its left magnitude endpoint. Otherwise
the odd magnitude would have an extra factor of two. -/
theorem strict_bin {d : Grid} {a : ℕ} (odd : a%2 = 1)
    (room : d.k < height a) : d.index a*2^height a < a*d.scale := by
  apply lt_of_le_of_ne (d.bin_spec a).1
  intro eq
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le room
  have factor : 2^height a = (2*2^j)*d.scale := by
    rw [hj,pow_add,pow_succ,scale]; ring
  rw [factor,← Nat.mul_assoc] at eq
  have := Nat.eq_of_mul_eq_mul_right d.scale_pos eq
  rw [← this,← Nat.mul_assoc,mul_comm _ 2, Nat.mul_assoc] at odd
  omega

end Collatz.Triples.Grid
