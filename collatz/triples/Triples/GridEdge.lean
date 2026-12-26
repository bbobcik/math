module

public import Triples.GridCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coverage of the normalization edges (Appendix A)

First multiply the magnitude without removing any factors of two.
In the source scale the integer part is one of four consecutive
possibilities. Its new height increases by one or two. Removing
the observed power of two then lowers the height by exactly the
same amount, so the normalized index is unchanged by that removal.
-/

@[expose] public section
namespace Collatz.Triples.Grid

variable {d : Grid} {a b g : ℕ}

/-- The recurrence on magnitudes with the sign fixed. Both
magnitudes are positive, including on an edge leaving the grid. -/
def Transition (d : Grid) (a b g : ℕ) :=
  3*d.signed a+d.q = 2^g*d.signed b

/-- Raw integer part before the change of height. -/
def oldIndex (d : Grid) (a b g : ℕ) :=
  2^g*b*d.scale / 2^height a

/-- Before normalization the four consecutive candidates starting at the raw index
cover the uncertainty in a source bin. -/
theorem raw_bounds (large : 2^(d.depth+1) ≤ a) (step : d.Transition a b g) :
    d.raw (d.index a) ≤ d.oldIndex a b g ∧
      d.oldIndex a b g < d.raw (d.index a)+4 := by
  obtain ⟨lo,hi⟩ := d.bin_spec a
  have room := (scale_room large).1
  unfold modulus at room
  unfold oldIndex raw
  rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity)]
  unfold Transition signed at step
  split at step
  · rename_i neg
    rw [ite_eq_left neg]
    have eq : 3*a = 2^g*b + d.q := by
      exact_mod_cast (show 3*(a : ℤ) = 2^g*(b : ℤ)+d.q by linarith)
    have one : 1 ≤ d.index a := (show 1 ≤ d.half by cases d <;> decide).trans
      (d.bin_range (lt_of_lt_of_le (by positivity) large)).1
    have e : (3*d.index a-1)*2^height a + 2^height a = 3*d.index a*2^height a := by
      rw [← Nat.succ_mul,show (3*d.index a-1).succ = 3*d.index a by omega]
    constructor <;> linarith only [lo,hi,e,room,Nat.zero_le (d.q*d.scale),congrArg (fun u => u*d.scale) eq]
  · rename_i pos
    rw [ite_eq_right pos]
    have eq : 3*a+d.q = 2^g*b := by exact_mod_cast step
    constructor <;> linarith only [lo,hi,room,Nat.zero_le (d.q*d.scale),congrArg (fun u => u*d.scale) eq]

/-- Divide by two in the lower half of the new range and by four
in the upper half. The inequalities include both extremal bins. -/
def factor (d : Grid) (u : ℕ) := if u < 2*d.scale then 2 else 4

/-- A factor of two or four brings the candidate into the normalized range. Keep the
inequalities integral until the final division. -/
theorem factor_bounds {u : ℕ} (pos : 0 < a)
    (lo : d.raw (d.index a) ≤ u) (hi : u < d.raw (d.index a)+4) :
    d.half*d.factor u ≤ u ∧ u < d.scale*d.factor u := by
  obtain ⟨low,high⟩ := d.bin_range pos
  have eq := d.half_eq
  have big : 8 ≤ d.scale := by cases d <;> decide
  unfold raw at lo hi
  unfold factor
  split <;> cases h : d.negative <;> simp only [h, Bool.false_eq_true,↓reduceIte] at lo hi <;> omega

/-- A power of two is uniquely identified by its relation to the
magnitude before division. -/
private theorem unique_length {m r t : ℕ} (lo : 2^r ≤ 2*m) (hi : m < 2^r)
    (left : 2^t ≤ 2*m) (right : m < 2^t) : 2^r = (2 : ℕ)^t := by
  rcases lt_trichotomy r t with h | h | h
  · have cmp := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+1 ≤ t from h)
    rw [pow_succ] at cmp
    omega
  · rw [h]
  · have cmp := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ r from h)
    rw [pow_succ] at cmp
    omega

/-- Recover both the height identity and the precise destination
index from the raw integer part. -/
theorem normalize (bp : 0 < b) (large : 2^(d.depth+1) ≤ a)
    (step : d.Transition a b g) :
    let u := d.oldIndex a b g
    2^height a*d.factor u = 2^g*2^height b ∧ d.index b = u/d.factor u := by
  let u := d.oldIndex a b g
  let f := d.factor u
  obtain ⟨lo,hi⟩ := raw_bounds large step
  obtain ⟨low,high⟩ := factor_bounds (lt_of_lt_of_le (by positivity) large) lo hi
  have left : d.half*f*2^height a ≤ 2^g*b*d.scale :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ)^height a)).mp low
  have right : 2^g*b*d.scale < d.scale*f*2^height a :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : ℕ)^height a)).mp high
  have scale := d.scale_pos
  have low' : 2^height a*f ≤ 2*(2^g*b) := by
    apply Nat.le_of_mul_le_mul_left _ scale
    linarith only [left,congrArg (fun v => v*f*2^height a) d.half_eq]
  have high' : 2^g*b < 2^height a*f := by
    apply Nat.lt_of_mul_lt_mul_left (a := d.scale)
    linarith only [right]
  obtain ⟨r,er⟩ : ∃ r : ℕ, f = 2^r := by
    unfold f factor
    split
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have eq : 2^height a*f = 2^g*2^height b := by
    rw [er,← pow_add] at low' high' ⊢
    rw [← pow_add]
    apply unique_length low' high'
    · rw [pow_add]
      linarith only [Nat.mul_le_mul_left (2^g) (height_spec bp).2]
    · rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left (height_spec bp).1 (by positivity)
  refine ⟨eq,?_⟩
  change d.index b = u/f
  rw [show u = 2^g*b*d.scale/2^height a from rfl,Nat.div_div_eq_div_mul,eq,
    Nat.mul_assoc,Nat.mul_div_mul_left _ _ (by positivity)]
  rfl

end Collatz.Triples.Grid
