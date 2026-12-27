module

public import Interchange.Family
public import Interchange.Finite
public import Interchange.Fifteen

/-! Small numbers quoted directly in the text and the two reader
companions. These checks complement the inequalities actually used
in the general proof. They run by reduction in the kernel. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

namespace Printed

/-- The upper path includes its first strict descent. The lower
path uses its own clock. Closure can ignore the odd budget here. -/
theorem clocks :
    (List.range 8).map (height 15) = [15,23,35,53,80,40,20,10] ∧
    height 13 1 = 20 ∧
    let small := List.range 15 ++ [17,20,26]
    small.all (fun a => small.contains (tick a)) = true ∧
    (List.range 6).all (fun a => !(small.contains (height 15 a))) = true := by
  decide +kernel

/-- Exact decimal cutoffs and strict inequalities in the probability
estimates. Each ratio is checked after clearing its denominators. -/
theorem scales :
    3^3024 < 2^4800 ∧ 2^4800 < 3^3200 ∧
    1000*20^3024*40^1776 ≤ 21^3024*37^1776 ∧
    1000*21^3200*9^1600 ≤ 20^3200*10^1600 ∧
    2^19200*(3*level 3) ≤ 2^(6*4800) ∧
    3*4800^36 ≤ 2^4800 ∧ 4801^36 < 2*4800^36 := by
  decide +kernel

/-- Printed comparisons in the signed proof and the shift payment. -/
theorem magnitudes :
    2^2518 < 3^1589 ∧ 2^11 < 3^7 ∧ 55^7 > 2^4*37^7 ∧
    3^634 < 2^1034 ∧ 3^630 < 400*2^990 ∧ 3^100 < 2^159 ∧
    2^79*101^50 ≤ 302^50 ∧ 2^79 ≤ 3^50 ∧
    2*360+3*67 = 921 ∧ 4+11*90+921 = 1915 ∧ 4+7*90+921+34 = 1589 := by
  decide +kernel

end Printed

/-- The isolated triples used for the illustration have equal length
and slope. Their ordinary numerators differ by two. -/
theorem Printed.triples :
    num [false,false,true] = 4 ∧ num [false,true,false] = 2 ∧
    realizes 4 [false,false,true] ∧ realizes 2 [false,true,false] ∧
    (List.range 4).map (height 4) = [4,2,1,2] ∧
    (List.range 4).map (height 2) = [2,1,2,1] := by
  unfold realizes
  decide +kernel

end Collatz.Interchange
