import Interchange

/-! Verification consumer. Inspect the quantifiers and dependencies
of the published results from the library's top-level import. -/
open Collatz.Interchange
#check fifteen
#print axioms fifteen
#check firstContact2016
#print example2016
#print matchAndMiss
#print aligned
#print visit
#print observed
#print contact
#print firstAt
#print noneThrough
#print axioms firstContact2016

/-! A second reading of the finite statement. We compute each value
from the preceding value, enumerate chronological inputs by index, and
sum individual odd indicators. The meeting time is the least element of
a set and the visitor's time is an unrestricted existential quantifier. -/
namespace Readback

def value (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i+1 =>
    let z := value n i
    if z%2 = 1 then (3*z+1)/2 else z/2

def spent (x t : ℕ) := ∑ i ∈ Finset.range t, value x i % 2

def record (n t : ℕ) := (List.range t).map fun i => decide (value n i % 2 = 1)

def eligible (n t x s : ℕ) :=
  x ∈ Set.Ioo 0 n ∧ value x s = value n t ∧ spent x s ≤ spent n t

def dates (n : ℕ) : Set ℕ := {t | n ≥ 2 ∧ (∀ r < t, value n r ≥ n) ∧
  ∃ x s, eligible n t x s}

theorem values (n i : ℕ) : value n i = height n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [value,ih,height_succ,Collatz.tick]
    dsimp only
    split_ifs <;> omega

theorem costs (n t : ℕ) : spent n t = odds n t := by
  induction t with
  | zero => simp [spent,odds,Collatz.InverseTree.forwardBits]
  | succ t ih =>
    rw [spent,Finset.sum_range_succ,values,odds_add]
    unfold spent at ih
    rw [ih]
    congr 1
    generalize height n t = z
    by_cases h : z%2 = 1 <;> simp [odds,Collatz.InverseTree.forwardBits,h]
    omega

theorem records (n t : ℕ) : record n t = Collatz.InverseTree.forwardBits t n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [record,List.range_succ,List.map_append,bits_add]
    unfold record at ih
    rw [ih,List.map_singleton,values]
    rfl

theorem visitors (n t x s : ℕ) : eligible n t x s ↔ visit n t x s := by
  simp only [eligible,visit,Set.mem_Ioo,values,costs]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.1.symm,h.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.1.symm,h.2.2.2⟩⟩

theorem meetings (n t : ℕ) : t ∈ dates n ↔ contact n t := by
  simp only [dates,Set.mem_ofPred,visitors,values,contact,observed,and_assoc]
  rfl

theorem first (n t : ℕ) : IsLeast (dates n) t ↔ firstAt n t := by
  constructor
  · intro h
    exact ⟨(meetings _ _).mp h.1,fun i hi c => hi.not_ge (h.2 ((meetings _ _).mpr c))⟩
  · intro h
    exact ⟨(meetings _ _).mpr h.1,fun i hi => le_of_not_gt fun lt =>
      h.2 i lt ((meetings _ _).mp hi)⟩

/-- Read the two suffixes from their actual starting values. The
remaining odd counts are computed afresh on both tracks. -/
def suffixMatch (n t x s i j : ℕ) :=
  ∃ r, i+r = t ∧ j+r = s ∧
    3^spent (value n i) r * (value n i+1) = 3^spent (value x j) r * (value x j+1)

theorem cuts (n t x s i j : ℕ) : suffixMatch n t x s i j ↔ aligned n t x s i j := by
  simp only [suffixMatch,values,costs,aligned]
  constructor
  · rintro ⟨r,rfl,rfl,h⟩
    exact ⟨by omega,by omega,by omega,by rw [suffix_odds,suffix_odds,h]⟩
  · rintro ⟨hi,hj,e,h⟩
    have a := suffix_odds n i (t-i)
    have b := suffix_odds x j (s-j)
    rw [Nat.add_sub_of_le hi] at a
    rw [Nat.add_sub_of_le hj] at b
    rw [a,b,← e] at h
    exact ⟨t-i,by omega,by omega,h⟩

/-- Write out the eleven inputs and the two final triples separately.
The 63 zeros here are followed by the initial zero of the triple. -/
def common := List.replicate 4 true ++
  (List.replicate 90 [false,true,true,true,true,false,true,true,true,false,false]).flatten ++
  List.replicate 921 true ++ [false,true,true,true,true,false] ++
  List.replicate 29 true ++ List.replicate 63 false

def left := common ++ [false,false,true,false,true,true]
def right := common ++ [false,true,false,false,true,true]

theorem words : left = Example.record Example.plus ∧ right = Example.record Example.minus ∧
    left.length = 2019 ∧ right.length = 2019 := by decide +kernel

/-- Independently stated first-contact decisions on all positive
realizations, with a second check of the signed comparison at tick 1915. -/
theorem decisions {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : record n 2019 = left) (b : record m 2019 = right) :
    n ≠ m ∧ IsLeast (dates n) 2016 ∧ (∀ t ∈ dates m, 2016 < t) ∧
    (∀ x s, eligible n 2016 x s →
      (∀ i ≤ 4, ∀ j, ¬ suffixMatch n 2016 x s i j) ∧
      ∃ j, suffixMatch n 2016 x s 1915 j ∧
        (spent (value x j) 101 : ℤ) - spent (value n 1915) 101 > 0) := by
  obtain ⟨l,r,hl,hr⟩ := words
  have A : realizes n (Example.record Example.plus) := by
    rw [← l]; exact ⟨hn,by rw [hl,← records,a]⟩
  have B : realizes m (Example.record Example.minus) := by
    rw [← r]; exact ⟨hm,by rw [hr,← records,b]⟩
  have th := firstContact2016
  unfold example2016 at th
  dsimp only at th
  obtain ⟨_,_,_,all⟩ := th
  have wa : Example.record Example.plus =
      (Example.front ++ ones 921 ++ crest 4 ++ crest 29 ++ zeros 64 ++ [false,true]) ++ lead := by
    simp only [Example.record,Example.tested,Example.plus,Example.shared,Example.stem,List.append_assoc]
  have wb : Example.record Example.minus =
      (Example.front ++ ones 921 ++ crest 4 ++ crest 29 ++ zeros 64 ++ [true,false]) ++ lead := by
    simp only [Example.record,Example.tested,Example.minus,Example.shared,Example.stem,List.append_assoc]
  rw [wa] at A
  rw [wb] at B
  obtain ⟨ne,_,_,_,_,_,_,yes,no,matchH,_⟩ := all n m A B
  refine ⟨ne,(first _ _).mpr yes,fun t ht => lt_of_not_ge
    (fun h => no t h ((meetings _ _).mp ht)),?_⟩
  intro x s h
  obtain ⟨miss,j,ok,gt⟩ := matchH x s ((visitors _ _ _ _).mp h)
  refine ⟨fun i hi j' e => miss i hi ⟨j',(cuts _ _ _ _ _ _).mp e⟩,
    j,(cuts _ _ _ _ _ _).mpr ok,?_⟩
  have ej : j+101 = s := by have := ok.2.2.1; have := ok.2.1; omega
  have cx := suffix_odds x j 101
  rw [ej] at cx
  have cn := suffix_odds n 1915 101
  change odds n 2016 - odds n 1915 = _ at cn
  rw [cx,cn] at gt
  simp only [values,costs]
  exact sub_pos.mpr (Int.ofNat_lt.mpr gt)

#print axioms decisions
end Readback

#check adjacent_decisions
#check clear_window
#check transfer
#check simultaneous
#check fixed_pair
#print axioms adjacent_decisions
#print axioms clear_window
#print axioms transfer
#print axioms simultaneous
#print axioms fixed_pair
#check Example.first_entries
#check Example.opening_weights
#print axioms Example.first_entries
#print axioms Example.opening_weights
#check positive_exit
#check sorted_failure
#check must_fall
#check exists_exit
#check Exit.necessary
#check Exit.select
#print Exit.Estimates
#print axioms positive_exit
#print axioms sorted_failure
#print axioms must_fall
#print axioms exists_exit
#print axioms Exit.necessary
#print axioms Exit.select
#check Trial.along
#check Law.group
#check initial_scale
#check Tests.upgraded
#check history_exists
#check History.large
#print History
#print Tests.pass
#print axioms Trial.along
#print axioms Tests.upgraded
#print axioms history_exists
#print axioms History.large
#check crossing
#check Pair.gap_limit
#check Pair.near_end
#check Pair.terminal
#check prep_exists
#check Guard.protect
#print Guard
#print protectedCut
#print axioms Pair.gap_limit
#print axioms Pair.near_end
#print axioms Pair.terminal
#print axioms prep_exists
#print axioms Guard.protect
#check Pair.passage
#check Route.recent
#check Route.miss
#print Route
#print axioms Pair.passage
#print axioms Route.recent
#print axioms Route.miss

#check Frame.exists_frame
#check Design.choose
#check Design.estimates
#check Design.visitor
#check Design.meets
#check compare_marks
#check firstContactInterchange
#print interchange
#print Family
#print Family.headWord
#print endings
#print goodAt
#print recent
#print full
#print tailWord
#print marks
#print closeAt
#print runs
#print inBand
#print realizes
#print many
#print axioms Frame.exists_frame
#print axioms Design.choose
#print axioms Design.estimates
#print axioms Design.visitor
#print axioms Design.meets
#print axioms compare_marks
#print axioms firstContactInterchange

namespace Readback

/-- The two inequalities in this test refer to different origins.
A greatest date below n is looked up on the unshortened incoming path. -/
def arrivals (n t m z D : ℕ) :=
  ∀ x s, eligible n t x s →
    (∀ i ≤ m, ∀ j, ¬ suffixMatch n t x s i j) ∧
    (∃ j r, suffixMatch n t x s z j ∧ z+r = t ∧ j+r = s ∧
      spent (value n z) r < spent (value x j) r) ∧
    (∃ j, IsGreatest {u | u ≤ s ∧ value x u < n} j ∧ s ≤ j+D)

theorem arrival_check {n t m z D : ℕ} (a : matchAndMiss n t m z) (b : recent n t D) :
    arrivals n t m z D := by
  intro x s e
  have v := (visitors _ _ _ _).mp e
  obtain ⟨neg,j,hit,lt⟩ := a x s v
  obtain ⟨u,le,below,more,age⟩ := b x s v
  refine ⟨fun i l k h => neg i l ⟨k,(cuts _ _ _ _ _ _).mp h⟩,
    ⟨j,t-z,(cuts _ _ _ _ _ _).mpr hit,Nat.add_sub_of_le hit.1,?_,?_⟩,
    ⟨u,⟨⟨le,by rwa [values]⟩,?_⟩,by omega⟩⟩
  · rw [hit.2.2.1,Nat.add_sub_of_le hit.2.1]
  · have l := suffix_odds n z (t-z)
    have r := suffix_odds x j (s-j)
    rw [Nat.add_sub_of_le hit.1] at l
    rw [Nat.add_sub_of_le hit.2.1] at r
    rw [l,r,← hit.2.2.1] at lt
    simpa only [values,costs] using lt
  · rintro i ⟨h,small⟩
    rw [values] at small
    exact le_of_not_gt (fun l => small.not_ge (more i l h))

/-- Read the two distinct starts from indexed bits, including the
next entrance. None of its three inputs are charged to the visitor. -/
theorem family_check {H ε : ℝ} {B : List Word} {m L : ℕ} {f : Family}
    (h : goodAt H B m f L ε) :
    let stem := f.headWord m L
    let commonPart := stem ++ crest f.a ++ B.flatten ++ crest f.g
    let t := (commonPart ++ f.left).length
    ∀ n n', 0 < n → 0 < n' →
      record n (t+3) = commonPart ++ f.left ++ [false,true,true] →
      record n' (t+3) = commonPart ++ f.right ++ [false,true,true] →
      n ≠ n' ∧ IsLeast (dates n) t ∧ (∀ r ∈ dates n', t < r) ∧
      arrivals n t m stem.length f.D := by
  intro stem c t n n' pos pos' bits bits'
  unfold goodAt at h
  dsimp only at h
  obtain ⟨len,_,_,_,_,_,_,_,_,all⟩ := h
  simp only [← List.append_assoc] at len all
  change (c ++ f.right).length = t at len
  have a : realizes n (c ++ f.left ++ lead) := by
    refine ⟨pos,?_⟩
    rw [List.length_append,← records]
    exact bits
  have b : realizes n' (c ++ f.right ++ lead) := by
    refine ⟨pos',?_⟩
    rw [List.length_append,len,← records]
    exact bits'
  obtain ⟨ne,_,_,_,_,yes,no,match0,age,_⟩ := all n n' a b
  exact ⟨ne,(first _ _).mpr yes,fun r l => lt_of_not_ge
    (fun le => no r le ((meetings _ _).mp l)),arrival_check match0 age⟩

#print axioms family_check
#check family_check
end Readback
#check Collatz.Interchange.firstContactInterchange
#check Collatz.Interchange.firstContact2016

#check Printed.clocks
#check Printed.scales
#check Printed.magnitudes
#check Printed.triples
#print axioms Printed.clocks
#print axioms Printed.scales
#print axioms Printed.magnitudes
#print axioms Printed.triples

/- Additional entries in the verification table. Checking these through
the same public import also catches a private or misnamed declaration. -/
#check visit.extend
#check many_all
#check affine_iff
#check lift_class
#check signed_realization
#check signed_magnitude
#check run_test
#check run_eq
#check allowance
#check unique_word
#check shifts_iff
#check pay
#check matching
#check isolate
#check Example.prefix_tests
#check Example.both
#check Example.rows
#check Example.closed
#check Example.score_table
#check Example.no_front
#check Example.no_low
#check Example.witnesses
#check Example.rows_opening
#check Example.match_miss
#check Trial.quiet.choose
#check Contracts.condition
#check History.after_fixed
#check Pair.error_bound
#check restart_match
#check uniform
#check no_rise_shift
#check close_equal
#check squeeze
#check assemble
#print axioms lift_class
#print axioms signed_realization
#print axioms signed_magnitude
#print axioms run_test
#print axioms unique_word

-- The scan uses the actual three-bit windows, including those which
-- overlap the next entrance. Its position bound excludes the final mark.
#print Collatz.Interchange.mark
#print Collatz.Interchange.scans
#check mark_end
#check full_iff_scan
#print axioms mark_end
#print axioms full_iff_scan
