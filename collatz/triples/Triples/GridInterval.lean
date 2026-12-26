module

public import Triples.GridBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# At most two words in a bin (Appendix A)

Let v be the residue at height H. Multiplication by D bounds v/2^H
between l and l+1 in scaled units. The extracted word has B possible
values and B≤D. The last attainable word is computed with a subtraction
of one before integer division, even at an exact upper boundary.
-/

@[expose] public section
namespace Collatz.Triples.Grid

/-- The word scale does not exceed the common denominator. Hence a grid interval can
meet at most two consecutive word cells. -/
theorem word_fits (d : Grid) : 2^d.bits ≤ d.modulus := by
  cases d <;> decide

/-- Write 2^H as B times U. Then the word is v/U. All four
comparisons below are integer comparisons. -/
theorem two_words {D B U v l : ℕ} (size : B ≤ D) (dp : 0 < D) (up : 0 < U)
    (lo : l*(B*U) ≤ D*v) (hi : D*v < (l+1)*(B*U)) :
    v/U = l*B/D ∨ v/U = ((l+1)*B-1)/D := by
  have lower : l*B/D ≤ v/U := by
    rw [Nat.le_div_iff_mul_le up]
    apply Nat.le_of_mul_le_mul_left _ dp
    have := Nat.mul_le_mul_right U (Nat.div_mul_le_self (l*B) D)
    linarith
  have upper : v/U ≤ ((l+1)*B-1)/D := by
    rw [Nat.le_div_iff_mul_le dp]
    have lt : v/U*D < (l+1)*B := by
      apply Nat.lt_of_mul_lt_mul_right (a := U)
      have := Nat.mul_le_mul_left D (Nat.div_mul_le_self v U)
      linarith
    omega
  have gap : ((l+1)*B-1)/D ≤ l*B/D+1 := by
    rw [Nat.div_le_iff_le_mul dp]
    have a := Nat.lt_div_mul_add (a := l*B) dp
    rw [Nat.add_mul,one_mul,Nat.add_mul,one_mul]
    omega
  omega

/-- High w bits of the H-bit residue. -/
theorem top_word (x H w : ℕ) (fits : w ≤ H) :
    x%2^H/2^(H-w) = x/2^(H-w)%2^w := by
  have e : (2 : ℕ)^H = 2^(H-w)*2^w := by rw [← pow_add,Nat.sub_add_cancel fits]
  rw [e,Nat.mod_mul_right_div_self]

/-- Every measured word meeting the bin has at least the certified
charge. This does not require the two endpoints to have triples at
the same positions. -/
theorem grid_charge {d : Grid} {b i x H K : ℕ} (fits : d.bits ≤ H) (width : H ≤ K)
    (lo : d.lower b i * 2^H ≤ d.modulus*(x%2^H))
    (hi : d.modulus*(x%2^H) < (d.lower b i+1)*2^H) :
    d.guaranteed b i ≤ copies x K := by
  have eq : (2 : ℕ)^H = 2^d.bits*2^(H-d.bits) := by
    rw [← pow_add,Nat.add_sub_of_le fits]
  have dp : 0 < d.modulus := lt_of_lt_of_le (by positivity) d.word_fits
  have words := two_words d.word_fits dp (by positivity : 0 < (2 : ℕ)^(H-d.bits))
    (l := d.lower b i) (v := x%2^H) (by rwa [← eq]) (by rwa [← eq])
  rw [top_word _ _ _ fits] at words
  apply le_trans _ (subword_le x (H-d.bits) d.bits K (by omega))
  unfold guaranteed
  rcases words with e | e
  · rw [e]; exact min_le_left _ _
  · rw [e]; exact min_le_right _ _

end Collatz.Triples.Grid
