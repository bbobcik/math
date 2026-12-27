module

public import Interchange.Lap

/-! Visitors for every positive realization on the successful side.
The 1,009-tick visitor is the first successor of the 1,010-tick visitor.
Both comparisons are with the original start n. -/
@[expose] public section
namespace Collatz.Interchange.Example

set_option exponentiation.threshold 2048

theorem witnesses {n : ℕ} (a : realizes n (record plus)) :
    let x := (height n 994 + 1)/2^12 - 1
    visit n 2016 x 1010 ∧ odds x 1010 = 955 ∧
    visit n 2016 (tick x) 1009 ∧ odds (tick x) 1009 = 954 := by
  intro x
  have r := (split a).2
  obtain ⟨_,large,small⟩ := room a
  have div : 2^12 ∣ height n 994+1 :=
    dvd_trans (pow_dvd_pow 2 (show 12 ≤ 921 by decide)) (run_dvd (split_word.mp r).1)
  have he : 2^12*(x+1) = height n 994+1 := by
    have := Nat.mul_div_cancel' div
    dsimp [x]
    omega
  have hp : 0 < x := by omega
  have shift : (↑(12 : ℕ) : ℤ) ∈ shifts plus := by rw [rows.2.1]; decide
  obtain ⟨hv,ho,hr⟩ := pay (r := 909) (d := 12) r hp he shift
  have l := lengths.2.2.2.1
  have p := lengths.2.2.2.2.2.1
  rw [l,← height_add] at hv
  rw [l,p] at ho
  have v : visit n 2016 x 1010 :=
    ⟨hp,by omega,hv.symm, by rw [count a l p]; exact ho.le.trans (by decide)⟩
  have successor : tick x < n := by unfold tick; split <;> omega
  refine ⟨v,ho,visit.afterOne v successor,?_⟩
  have odd : odds x 1 = 1 := by
    change realizes x (ones 1 ++ ones 908) at hr
    exact weight (split_word.mp hr).1
  have sum := odds_add x 1 1009
  change odds x 1010 = odds x 1 + odds (tick x) 1009 at sum
  change odds x 1010 = 955 at ho
  omega

end Collatz.Interchange.Example
