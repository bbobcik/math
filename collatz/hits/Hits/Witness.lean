module

public import Hits.Count
import Mathlib.Tactic.Linarith

/-! # The two sharp cutoffs

A successful replay exhibits an actual stopped path. The short
certificates use only gaps one through three. No completeness of
this restricted search is used for the lower bound.
-/

@[expose] public section
namespace Collatz.Hits
open Triples Real

private def divisor (x : ℕ) :=
  if (3*x+1)%4 = 2 then 2 else if (3*x+1)%8 = 4 then 4 else 8

private def nextOdd (x : ℕ) := (3*x+1) / divisor x

/-- b is the starting value, c the count already accumulated,
and f the required final count. Test the endpoint without charging it. -/
private def replay (b K f : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, c => decide (b ≤ x) && decide (c = f)
  | n+1, x, c =>
    decide (x % 2 = 1) && decide (1 < x) &&
    decide (3*x+1 = divisor x * nextOdd x) && decide (nextOdd x % 2 = 1) &&
    replay b K f n (nextOdd x) (c + indicator x K)

private theorem sound {b K f n x c : ℕ} (hb : 1 < b)
    (h : replay b K f n x c = true) :
    ∃ y : ℕ → ℕ, y 0 = x ∧ (∀ i ≤ n, 1 < y i) ∧ (∀ i < n, Step (y i) (y (i+1))) ∧
      b ≤ y n ∧ c + count y K n = f := by
  induction n generalizing x c with
  | zero =>
    simp [replay] at h
    exact ⟨fun _ => x,rfl,fun _ _ => hb.trans_le h.1,fun _ hi => by omega,h.1,by simpa [count] using h.2⟩
  | succ n ih =>
    simp only [replay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_,live⟩,eq⟩,odd⟩,rest⟩ := h
    obtain ⟨y,first,hy,steps,finish,total⟩ := ih rest
    let z : ℕ → ℕ := fun i => match i with
      | 0 => x
      | j+1 => y j
    have splitCount (j : ℕ) : count z K (j+1) = indicator x K + count y K j := by
      induction j with
      | zero => simp [count,z]
      | succ j hj => rw [count,hj]; conv => rhs; rw [count,← Nat.add_assoc]
    refine ⟨z,rfl,?_,?_,finish,by rw [splitCount,← Nat.add_assoc]; exact total⟩
    · rintro (_|i) hi
      · exact live
      exact hy i (by omega)
    · rintro (_|i) hi
      · change Step x (y 0)
        rw [first]
        refine ⟨odd,?_⟩
        unfold divisor at eq
        split at eq
        · exact ⟨1,by decide,eq⟩
        split at eq
        · exact ⟨2,by decide,eq⟩
        exact ⟨3,by decide,eq⟩
      exact steps i (by omega)

private theorem certified {b K f n : ℕ} (hb : 1 < b) (odd : b % 2 = 1)
    (h : replay b K f n b 0 = true) :
    ∃ y, Path y n ∧ y 0 = b ∧ count y K n = f := by
  obtain ⟨y,e,live,steps,last,total⟩ := sound hb h
  exact ⟨y,⟨e.symm ▸ odd,live,steps,e.symm ▸ last⟩,e,by omega⟩

def shortStart : ℕ := 98818019831234574894171
def narrowStart : ℕ :=
  284740883581147763699062386930934626535910873161084187165211316458960053421198507507870045109064541642178326588352630346024003769066997244440816236099948534146942095913096295418286242432005518830229144541481051836000794619852345328350336134452157489922305320151983141414897291137083331032427913746946069549059827131363005246721742909452033795273468987506602561806859795693556404005528301827257485161225309429651597443724493586633839419194442072693718944539

theorem short : ∃ y, Path y 18 ∧ y 0 = shortStart ∧ count y 49 18 = 6 := by
  exact certified (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem narrow : ∃ y, Path y 925 ∧ y 0 = narrowStart ∧ count y 48 925 = 382 := by
  exact certified (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Collatz.Hits
