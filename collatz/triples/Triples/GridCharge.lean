module

public import Triples.Bin
import Mathlib.Tactic.Linarith

/-!
# Locating the observed word in its signed bin (Appendix A)

Set v = x mod 2^H. The two sides of qv = b·2^H + signed(a)
agree modulo q and modulo 2^H. Their ranges make this an equality.
Multiplying by the scale S then gives the bin inequalities.
-/

@[expose] public section
namespace Collatz.Triples.Grid

variable {d : Grid} {a x H K : ℕ}

/-- Identify the residue without any approximation of b/q. -/
theorem phase_identity (eligible : d.admits a = true) (high : a < 2^H)
    (matchAt : (d.q : ℤ)*x ≡ d.signed a [ZMOD 2^H]) :
    (d.q : ℤ)*((x%2^H : ℕ) : ℤ) = 2^H*(d.phase a H : ℤ)+d.signed a := by
  let b := d.phase a H
  obtain ⟨mem,phaseEq⟩ := phase_spec eligible H
  obtain ⟨lt,nonzero,_,_⟩ := phase_facts mem
  have gp := d.q_pos
  have qp : (0 : ℤ) < d.q := by positivity
  have hp : (0 : ℤ) < 2^H := by positivity
  have low : (a : ℤ) < 2^H := by exact_mod_cast high
  have range : 0 ≤ (2 : ℤ)^H*(b : ℤ)+d.signed a ∧
      (2 : ℤ)^H*(b : ℤ)+d.signed a < d.q*2^H := by
    have le : (b : ℤ)+1 ≤ d.q := by exact_mod_cast lt
    have up := mul_le_mul_of_nonneg_left le hp.le
    unfold signed
    split
    · rename_i h
      have := mul_le_mul_of_nonneg_left
        (by exact_mod_cast nonzero h : (1 : ℤ) ≤ b) hp.le
      constructor <;> linarith
    · exact ⟨by positivity,by linarith⟩
  push_cast
  have powEq : (d.q : ℤ)*(x%2^H : ℤ) ≡ 2^H*(b : ℤ)+d.signed a [ZMOD 2^H] := by
    have red : (x : ℤ)%2^H ≡ x [ZMOD 2^H] := Int.emod_emod _ _
    have zero : (2 : ℤ)^H*(b : ℤ) ≡ 0 [ZMOD 2^H] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    exact ((red.mul_left _).trans matchAt).trans (by simp)
  have denEq : (d.q : ℤ)*(x%2^H : ℤ) ≡ 2^H*(b : ℤ)+d.signed a [ZMOD d.q] := by
    apply (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
    simpa using (phaseEq.add_right (d.signed a)).symm
  have cop : IsCoprime (d.q : ℤ) (2^H : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_pow,Int.natAbs_natCast]
    exact d.coprime.pow_right H
  have eq := Int.modEq_iff_dvd.mpr (cop.mul_dvd denEq.dvd powEq.dvd)
  have lo := mul_nonneg qp.le (Int.emod_nonneg (x : ℤ) hp.ne')
  have hi := mul_lt_mul_of_pos_left (Int.emod_lt_of_pos (x : ℤ) hp) qp
  exact (Int.emod_eq_of_lt lo hi).symm.trans (Eq.trans eq (Int.emod_eq_of_lt range.1 range.2))

/-- The orientation of the bin reverses on the negative branch.
Strictness at its upper endpoint follows from oddness. -/
theorem measured_charge (eligible : d.admits a = true) (odd : a%2 = 1)
    (large : 2^(d.depth+1) ≤ a) (width : height a ≤ K)
    (matchAt : (d.q : ℤ)*x ≡ d.signed a [ZMOD 2^K]) :
    d.guaranteed (d.phase a (height a)) (d.index a) ≤ copies x K := by
  have pos : 0 < a := by omega
  have eq := phase_identity eligible (height_spec pos).1
    (Int.ModEq.of_dvd (pow_dvd_pow _ width) matchAt)
  obtain ⟨_,fits,room⟩ := scale_room large
  obtain ⟨lo,hi⟩ := d.bin_spec a
  let b := d.phase a (height a)
  have mem := (phase_spec eligible (height a)).1
  apply grid_charge fits width
  all_goals
    unfold lower modulus
    unfold signed at eq
    split at eq
    · rename_i neg
      rw [ite_eq_left neg]
      have exactNat : d.q*(x%2^height a)+a = 2^height a*b := by
        exact_mod_cast (show (d.q : ℤ)*((x%2^height a : ℕ) : ℤ)+a =
          2^height a*(b : ℤ) by unfold b; linarith)
      have bp : 0 < b := (phase_facts mem).2.1 neg
      have full := Nat.le_mul_of_pos_left d.scale bp
      have left := (d.bin_range pos).2
      have sub : (b*d.scale-d.index a-1+1+d.index a)*2^height a =
          b*d.scale*2^height a := by rw [show b*d.scale-d.index a-1+1+d.index a =
            b*d.scale by omega]
      have strict := strict_bin odd (room neg)
      unfold b at *
      linarith only [sub,strict,hi,congrArg (fun u => u*d.scale) exactNat]
    · rename_i neg
      rw [ite_eq_right neg]
      have exactNat : d.q*(x%2^height a) = 2^height a*b+a := by exact_mod_cast eq
      unfold b at *
      linarith only [lo,hi,congrArg (fun u => u*d.scale) exactNat]

end Collatz.Triples.Grid
