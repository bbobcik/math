module

public import Interchange.Payment
public import Interchange.Lifts

/-! The tested words and the three short suffix calculations. The
ninety blocks end just before the run of 921 odd inputs. The lookahead
identifies the next entrance without charging the original clock. -/
@[expose] public section
namespace Collatz.Interchange.Example

def lap := crest 4 ++ crest 3 ++ zeros 2
def front := ones 4 ++ repeated 90 lap
def stem := crest 4 ++ crest 29
def shared := stem ++ zeros 64
def plus := shared ++ [false,true]
def minus := shared ++ [true,false]
def before := shared ++ [false]
def tested (w : Word) := front ++ (ones 921 ++ w)
def record (w : Word) := tested w ++ lead

theorem lengths : front.length = 994 ∧ front.count true = 634 ∧
    shared.length = 99 ∧ plus.length = 101 ∧ minus.length = 101 ∧
    plus.count true = 34 ∧ minus.count true = 34 ∧ before.length = 100 ∧
    before.count true = 33 := by decide +kernel

set_option maxHeartbeats 5000000 in
/-- Each row gives the entire list of possible excesses, with zero and
negative values retained. These are suffix tests, before payment. -/
theorem rows : shifts before = [-1,0] ∧ shifts plus = [-1,0,9,10,11,12] ∧
    shifts minus = [-1,0] := by decide +kernel

theorem distinct {n m : ℕ} (a : realizes n (record plus)) (b : realizes m (record minus)) :
    n ≠ m := by
  apply different a b
  · simp only [record,tested,List.length_append,lengths.2.2.2.1,lengths.2.2.2.2.1]
  · simp [record,tested,plus,minus]

theorem split {n : ℕ} {w : Word} (h : realizes n (record w)) :
    realizes n front ∧ realizes (height n 994) (ones 921 ++ w) := by
  have a := split_word.mp (split_word.mp h).1
  rw [lengths.1] at a
  exact a

theorem count {n : ℕ} {w : Word} (h : realizes n (record w))
    (l : w.length = 101) (p : w.count true = 34) : odds n 2016 = 1589 := by
  have a := weight (split_word.mp h).1
  rw [tested,List.length_append,List.length_append,List.count_append,List.count_append,
    lengths.1,lengths.2.1,ones_len,ones_weight,l,p] at a
  exact a

end Collatz.Interchange.Example
