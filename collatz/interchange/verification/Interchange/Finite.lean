module

public import Interchange.Miss

/-! The 2,016-tick proposition. No part of the unbounded construction
enters this proof. The two words include three further parity bits.
The observation and both odd counts stop before these bits. -/
@[expose] public section
namespace Collatz.Interchange
open Example

/-- Two adjacent final parities give opposite decisions for all
positive lifts. Both stated arrivals use the very same original start. -/
theorem firstContact2016 : example2016 := by
  let c := front ++ ones 921 ++ crest 4 ++ crest 29 ++ zeros 64
  have len : c.length = 2014 := by
    change (front ++ ones 921 ++ crest 4 ++ crest 29 ++ zeros 64).length = 2014
    rw [List.length_append,List.length_append,List.length_append,List.length_append,
        lengths.1,ones_len]
    decide +kernel
  have l : c ++ [false,true] ++ lead = record plus := by
    simp only [c,record,tested,plus,shared,stem,List.append_assoc]
  have r : c ++ [true,false] ++ lead = record minus := by
    simp only [c,record,tested,minus,shared,stem,List.append_assoc]
  refine ⟨len, many_all _, many_all _, ?_⟩
  intro n m a b
  change realizes n (c ++ [false,true] ++ lead) at a
  change realizes m (c ++ [true,false] ++ lead) at b
  rw [l] at a
  rw [r] at b
  obtain ⟨ne,an,am,pn,pm,gn,gm⟩ := both a b
  have witness := witnesses a
  rw [← lengths.1] at witness
  exact ⟨ne,an,am,pn,pm,gn,gm,plus_first a,minus_none b,match_miss a,witness⟩

end Collatz.Interchange
