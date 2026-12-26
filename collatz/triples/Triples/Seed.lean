module

public import Triples.Long
import Mathlib.Tactic.Linarith

/-!
# Seeding a strip from a later change (Section 5)

The mark at 4m in row 2m prevents all the low 4m+1 bits from
agreeing at any earlier time. In the absence of long runs, continue
from a low mark until the last mark at or below 5m. This brackets
a fixed fraction of the desired width.
-/

@[expose] public section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- After three pairs of steps the factor 9/16 has already more
than halved the relative size of the error. -/
private theorem error_room {m k : ℕ} (size : 3 ≤ m) (time : k ≤ 2*m) :
    (3 : ℤ)^k ≤ 2^(4*m-1) := by
  apply (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 3) time).trans
  clear time
  induction m, size using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show 2*(m+1) = 2*m+2 by omega,show 4*(m+1)-1 = 4*m-1+4 by omega,
      pow_add,pow_add]
    exact mul_le_mul ih (by decide) (by positivity) (by positivity)

/-- Each earlier row has a mark somewhere among positions 1 through
4m. This uses the actual integer carries at every step. -/
theorem seed {x : ℕ → ℤ} {m t : ℕ} (size : 3 ≤ m)
    (step : ∀ i < 2*m, TripleStep (x i) (x (i+1)))
    (last : Mark (x (2*m)) (4*m)) (time : t ≤ 2*m) :
    ∃ j ≤ 4*m, Mark (x t) j := by
  by_contra! h
  have eq := flat_low (y := x t) (b := 4*m+1) (by omega)
    (fun i _ hi => h i (by omega))
  let A := rounded (x t) (4*m+1)
  let k := 2*m-t
  have e : x t + upper (x t) (4*m+1-1) % 2 = 2^(4*m+1)*A := eq
  have r := propagate (a := 2^(4*m+1)*A) (r := 1)
    (by omega : _ ≤ x t) (by omega) k (fun i _ hi => step i (by unfold k at hi; omega))
  rw [show t+k = 2*m by unfold k; omega,pow_succ (2 : ℤ)] at r
  have bound := error_room (k := k) size (by unfold k; omega)
  have cut : 4*m-1+1 = 4*m := by omega
  have cmp := near_mark (j := 4*m-1) (A := 2*(3^k*A)) (y := x (2*m))
    (by rw [cut]; linarith) (by rw [cut]; linarith)
  rw [cut] at cmp
  have := cmp.mp last
  omega

/-- Each mark at or below 5m has a successor fewer than g positions
away. The last successor may itself lie outside the strip. -/
def ShortGaps (y : ℤ) (m g : ℕ) : Prop :=
  ∀ j ≤ 5*m, Mark y j → ∃ i, j < i ∧ i < j+g ∧ Mark y i

/-- A low seed and the last internal mark suffice for the area bound.
Every adjacent pair also satisfies the age cutoff. -/
theorem short_span {y : ℤ} {m g : ℕ} (small : 2*g ≤ m)
    (low : ∃ j ≤ 4*m, Mark y j) (short : ShortGaps y m g) :
    Span y 1 (5*m) g g (m/2) := by
  obtain ⟨j,hj,mj⟩ := low
  let s := changes y 1 (5*m)
  have mem : j ∈ s := mem_changes.mpr ⟨mj.1,by omega,mj⟩
  have ne : s.Nonempty := ⟨j,mem⟩
  have first := s.min'_mem ne
  have last := s.max'_mem ne
  obtain ⟨_,le,mark⟩ := mem_changes.mp last
  obtain ⟨i,lt,hi,mi⟩ := short _ le mark
  have outside : 5*m < i := by
    by_contra! h
    exact (not_lt.mpr (s.le_max' i (mem_changes.mpr ⟨mi.1,h,mi⟩))) lt
  have := s.min'_le j mem
  refine ⟨⟨_,_,first,last,by omega,fun a ha =>
    ⟨s.min'_le a ha,s.le_max' a ha⟩,Or.inl le_rfl⟩,?_⟩
  intro l u _ hu adj
  have := adj.lt
  obtain ⟨k,hk,hg,mk⟩ := short l (by omega) adj.left
  by_contra! h
  exact adj.gap k hk (by omega) mk

end Collatz.Triples
