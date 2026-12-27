module

public import Interchange.Above
public import Interchange.Lap

/-! No tested prefix of either record reaches the starting height
again. Only the common slope is needed at the last tick. -/
@[expose] public section
namespace Collatz.Interchange.Example

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem prefix_tests : high (tested plus) 1 1 = true ∧ high (tested minus) 1 1 = true := by
  decide +kernel

set_option exponentiation.threshold 4096 in
theorem heights {n : ℕ} {w : Word} (h : realizes n (record w))
    (l : w.length = 101) (p : w.count true = 34) (test : high (tested w) 1 1 = true) :
    above n 2016 ∧ odds n 2016 = 1589 ∧ 2^502*n < height n 2016 := by
  have hw := (split_word.mp h).1
  have len : (tested w).length = 2016 := by
    rw [tested,List.length_append,List.length_append,lengths.1,ones_len,l]
  have price := count h l p
  have hwgt := weight hw
  rw [len,price] at hwgt
  refine ⟨len ▸ above_of_high hw (room h).1 test,price,?_⟩
  have e : 2^(tested w).length*2^502 < (3:ℕ)^(tested w).count true := by
    rw [len,← hwgt]
    decide +kernel
  exact len ▸ endpoint_gain hw e

/-- All height and budget conclusions hold simultaneously on every
pair of positive realizations. -/
theorem both {n m : ℕ} (a : realizes n (record plus)) (b : realizes m (record minus)) :
    n ≠ m ∧ above n 2016 ∧ above m 2016 ∧ odds n 2016 = 1589 ∧ odds m 2016 = 1589 ∧
    2^502*n < height n 2016 ∧ 2^502*m < height m 2016 := by
  obtain ⟨_,_,_,lp,lm,pp,pm,_⟩ := lengths
  obtain ⟨an,bn,cn⟩ := heights a lp pp prefix_tests.1
  obtain ⟨am,bm,cm⟩ := heights b lm pm prefix_tests.2
  exact ⟨distinct a b,an,am,bn,bm,cn,cm⟩

end Collatz.Interchange.Example
