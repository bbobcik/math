module

public import Triples.TailClass
public import Triples.GridWeight
public import Triples.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction from denominator 805 (Appendix A)

The mask for a grid is applied to the unsigned numerator. Keeping
the sign fixed permits cancellation before the odd division. This
also transfers a matching finite word without loss of precision.
-/

@[expose] public section
namespace Collatz.Triples.Grid

/-- Common factor removed from the numerator and 805 to reach this grid. -/
def cofactor (d : Grid) := 805/d.q
/-- Unsigned numerator after division by the grid cofactor. The fit condition below
guarantees exact division. -/
def mag (d : Grid) (z : ℤ) := z.natAbs/d.cofactor

/-- The cofactor is positive and odd, so it can be cancelled both in integer
identities and in binary congruences. -/
theorem factors (d : Grid) : 0 < d.cofactor ∧ d.cofactor* d.q = 805 ∧
    d.cofactor.Coprime 2 := by cases d <;> decide

/-- Compatibility with a grid records sign, exact divisibility and the allowed residue
of the reduced magnitude. -/
structure Fits (d : Grid) (z : ℤ) : Prop where
  sign : d.negative = decide (z < 0)
  dvd : d.cofactor ∣ z.natAbs
  maskOK : d.admits (d.mag z) = true

/-- Executable test on an unsigned residue for the finite classification of
numerators. -/
private def covers (b : Bool) (r : ℕ) (d : Grid) :=
  d.negative == b && r%d.cofactor == 0 && d.admits (r/d.cofactor)

/-- Only residues in the tail list have to be classified. -/
theorem classify {z : ℤ} (h : Allowed z) : ∃ d : Grid, d.Fits z := by
  let grids := [pos1,pos5,neg5,pos7,neg7,pos23,neg23]
  have check : phases.all (fun r =>
      grids.any (covers false ((805-r)%805)) &&
      (r == 0 || grids.any (covers true r))) = true := by decide +kernel
  obtain ⟨pos,neg⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp check _ h.1)
  have ex : grids.any (covers (decide (z < 0)) (z.natAbs%805)) = true := by
    by_cases hz : z < 0
    · rw [decide_eq_true hz,show z.natAbs%805 = (-z%805).toNat by omega]
      have := h.2 hz
      exact ((Bool.or_eq_true _ _).mp neg).resolve_left (by simp; omega)
    · rw [decide_eq_false hz,show z.natAbs%805 = (805-(-z%805).toNat)%805 by omega]
      exact pos
  obtain ⟨d,_,ok⟩ := List.any_eq_true.mp ex
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨d,ok.1.1,?_,?_⟩
  · have eq := ok.1.2
    rw [Nat.mod_mod_of_dvd _ (show d.cofactor ∣ 805 from ⟨_,d.factors.2.1.symm⟩)] at eq
    exact Nat.dvd_of_mod_eq_zero eq
  · have eq := ok.2
    unfold admits at eq
    unfold admits mag
    rw [← d.factors.2.1,Nat.mul_comm d.cofactor, Nat.mod_mul_left_div_self,Nat.mod_mod] at eq
    exact eq

/-- Reconstruct the original numerator from its reduced magnitude and the fixed sign
and cofactor of the grid. -/
theorem Fits.recover {d : Grid} {z : ℤ} (h : d.Fits z) :
    (d.cofactor : ℤ)*d.signed (d.mag z) = z := by
  have eq : (d.cofactor : ℤ)*(d.mag z : ℤ) = ↑z.natAbs := by
    exact_mod_cast Nat.mul_div_cancel' h.dvd
  unfold signed
  rw [h.sign]
  split
  · rw [mul_neg,eq]; simp_all only [decide_eq_true_eq]; omega
  · simp only [decide_eq_true_eq] at *; omega


/-- The mask is invariant under both multipliers. -/
theorem invariant (d : Grid) (a : ℕ) :
    d.admits (2*a) = d.admits a ∧ d.admits (3*a) = d.admits a := by
  have check : ∀ i : Fin d.q,
      d.admits (2*i.val) = d.admits i ∧ d.admits (3*i.val) = d.admits i := by
    cases d <;> decide +kernel
  have h := check ⟨_,Nat.mod_lt a d.q_pos⟩
  simpa only [admits,Nat.mod_mod,Nat.mul_mod_mod] using h

/-- Dividing out the common factor preserves oddness of the numerator. -/
theorem Fits.odd {d : Grid} {z : ℤ} (h : d.Fits z) (hz : z%2 = 1) :
    d.mag z%2 = 1 := by
  have e : d.cofactor*d.mag z = z.natAbs := Nat.mul_div_cancel' h.dvd
  have hf : d.cofactor%2 = 1 := by cases d <;> decide
  have := Nat.mul_mod d.cofactor (d.mag z) 2
  rw [e,hf,one_mul,Nat.mod_mod] at this
  omega

/-- Cancel the odd common factor, preserving the exact division
count even when the quotient enters the small range. -/
theorem Fits.advance {d : Grid} {z w : ℤ} {g : ℕ} (h : d.Fits z)
    (s : SignedStep z w g) (sign : d.negative = decide (w < 0)) :
    d.Fits w ∧ d.Transition (d.mag z) (d.mag w) g ∧ d.next (d.mag z) = d.mag w := by
  have f : (d.cofactor : ℤ)*d.q = 805 := by exact_mod_cast d.factors.2.1
  have eq : (d.cofactor : ℤ)*(3*d.signed (d.mag z)+d.q) = 2^g*w := by
    linarith only [s.eq,h.recover,f]
  -- The cofactor divides the scaled destination. Since it is odd, it already divides
  -- the destination itself.
  have dvd : d.cofactor ∣ w.natAbs := by
    apply (d.factors.2.2.pow_right g).dvd_of_dvd_mul_left
    have div : (d.cofactor : ℤ) ∣ 2^g*w := ⟨_,eq.symm⟩
    simpa [Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr div
  have recov : (d.cofactor : ℤ)*d.signed (d.mag w) = w := by
    have e : (d.cofactor : ℤ)*(d.mag w : ℤ) = ↑w.natAbs := by
      exact_mod_cast Nat.mul_div_cancel' dvd
    unfold signed
    rw [sign]
    split <;> simp only [decide_eq_true_eq,mul_neg] at * <;> omega
  have step : d.Transition (d.mag z) (d.mag w) g := by
    apply mul_left_cancel₀ (show (d.cofactor : ℤ) ≠ 0 by have := d.factors.1; omega)
    rw [eq,mul_left_comm,recov]
  -- Separate the signs before using natural subtraction. In the negative case the
  -- transition guarantees that no truncation occurs.
  have arith : (if d.negative then 3*d.mag z-d.q else 3*d.mag z+d.q) = 2^g*d.mag w ∧
      3*d.mag z ≡ 2^g*d.mag w [MOD d.q] := by
    unfold Transition signed at step
    split at step <;> rename_i b <;> simp only [b,ite_true,ite_false,Bool.false_eq_true] <;>
      constructor
    · have e : 3*d.mag z = 2^g*d.mag w + d.q := by
        zify; linarith
      omega
    · apply Int.natCast_modEq_iff.mp
      push_cast
      exact Int.modEq_iff_dvd.mpr ⟨-1, by linarith⟩
    · zify; linarith
    · apply Int.natCast_modEq_iff.mp
      push_cast
      exact Int.modEq_iff_dvd.mpr ⟨1,by linarith⟩
  have mask : d.admits (2^g*d.mag w) = d.admits (d.mag w) := by
    clear * - d g w
    induction g with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_assoc,(invariant _ _).1,ih]
  have hw : d.Fits w := by
    refine ⟨sign,dvd,?_⟩
    rw [← mask,show d.admits (2^g*d.mag w) = d.admits (3*d.mag z) by
      unfold admits; rw [arith.2.symm],(invariant _ _).2,h.maskOK]
  refine ⟨hw,step,?_⟩
  rw [next,arith.1,removeTwos_eq (hw.odd s.odd)]


/-- Transfer a low word from the common to the reduced denominator. -/
theorem Fits.transfer {d : Grid} {z : ℤ} {x k : ℕ} (h : d.Fits z) (m : Matches x z k) :
    (d.q : ℤ)*x ≡ d.signed (d.mag z) [ZMOD 2^k] := by
  have gcd : Int.gcd ((2 : ℤ)^k) d.cofactor = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_pow]
    exact (d.factors.2.2.symm.pow_left k).gcd_eq_one
  have e : (d.cofactor : ℤ)*(d.q*x : ℤ) ≡
      (d.cofactor : ℤ)*d.signed (d.mag z) [ZMOD 2^k] := by
    rw [← mul_assoc,h.recover,← Nat.cast_mul,d.factors.2.1]
    exact m
  have eq := Int.ModEq.cancel_left_div_gcd (by positivity) e
  rwa [gcd,Int.natCast_one,Int.ediv_one] at eq

end Collatz.Triples.Grid
