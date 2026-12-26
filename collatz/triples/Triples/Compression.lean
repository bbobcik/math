module

public import Triples.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compressing an unmarked interval (Sections 4 and 7)

A string of zeros leaves only the residue below the string. A string
of ones gives that residue minus the next power of two. We keep the
result as a signed representative for 805 times the original odd
integer. The modulus records precisely how far the observation reaches.
-/

@[expose] public section
namespace Collatz.Triples

/-- Agreement of the low H bits of an odd input with the rational z/805.
The denominator is odd, so it is a unit at every positive precision. -/
def Matches (x : ℕ) (z : ℤ) (H : ℕ) : Prop :=
  805*(x : ℤ) ≡ z [ZMOD 2^H]

/-- Discard the high bits of a match when two representatives were obtained at
different precisions. -/
theorem Matches.lower {x : ℕ} {z : ℤ} {H L : ℕ} (h : Matches x z H) (le : L ≤ H) :
    Matches x z L := Int.ModEq.of_dvd (pow_dvd_pow _ le) h

/-- Two congruent representatives less than a modulus apart agree. -/
theorem signed_unique {z w : ℤ} {H : ℕ} (h : z ≡ w [ZMOD 2^H])
    (small : |w-z| < 2^H) : z = w := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h.dvd
  rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos (by positivity : 0 < (2 : ℤ)^H)]
  exact small

/-- Without any interior change the interval [A,H) is constant.
Either endpoint of the low interval is allowed in the size bound. -/
theorem compress {y : ℤ} {A H : ℕ} (size : A < H)
    (flat : ∀ i, A < i → i < H → ¬ Mark y i) :
    ∃ z : ℤ, |z| ≤ 2^A ∧ y ≡ z [ZMOD 2^H] := by
  let e := upper (upper y A) (H-A-1) % 2
  let q := rounded (upper y A) (H-A)
  have f : upper y A + e = 2^(H-A)*q :=
    flat_low (by omega) (fun i hi lt mark =>
      flat _ (by omega) (by omega) ((shift_mark y A hi).mp mark))
  have p : (0 : ℤ) < 2^A := by positivity
  have rem := Int.emod_add_mul_ediv y (2^A)
  have lo := Int.emod_nonneg y p.ne'
  have hi := Int.emod_lt_of_pos y p
  refine ⟨y%2^A - 2^A*e,?_,Int.modEq_iff_dvd.mpr ⟨-q,?_⟩⟩
  · have bit : e = 0 ∨ e = 1 := Int.emod_two_eq_zero_or_one _
    rcases bit with h | h <;> rw [h,abs_le] <;> constructor <;> linarith
  · have h := congrArg (fun v => (2 : ℤ)^A*v) f
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le size.le] at h
    unfold upper at h
    linarith

/-- A low-cost block has a small representative. Both the block
length and the upper cut may be chosen after the exponent. -/
theorem block_compression {β : ℝ} (hb : 0 < β) (hb1 : β < 1) :
    ∃ (M : ℕ) (c : ℝ), 0 < c ∧ ∀ (m K H : ℕ) (x s : ℕ → ℕ),
      M ≤ m → Diagram x s (2*m) → s 0 = 0 →
      5*m < H → H+3*m+s (2*m) ≤ K → (cost x K (2*m) : ℝ) < c * mass β m →
      ∃ z : ℤ, |z| ≤ 2^(5*m) ∧ Matches (x (2*m)) z H := by
  obtain ⟨M,c,hc,count⟩ := window_count hb hb1
  refine ⟨M,c,hc,?_⟩
  intro m K H x s big p start size room cheap
  apply compress size
  intro i lo hi mark
  exact (not_le.mpr cheap) (count m K i x s big p start lo.le (by omega) mark)

end Collatz.Triples
