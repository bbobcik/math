module

public import Triples.Shadow
import Mathlib.Tactic.Ring

/-!
# Changes across a growing window (Section 4)

In contrast with the local estimate, the measured changes here are
in the actual products 805x. The offset varies with the row. A fixed
bound D on the divisions in 25 steps on either side keeps all the
witnesses inside the window.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- Enough room in time and in both directions of the alignment. -/
def Inside (s : ℕ → ℕ) (N D i : ℕ) : Prop :=
  25 ≤ i ∧ i+25 < N ∧ s (i+25) ≤ s i+D ∧ s i ≤ s (i-25)+D

/-- All usable changes, before splitting into bands. -/
def usable (x s : ℕ → ℕ) (K N D : ℕ) : Finset Position :=
  ((range N).filter (Inside s N D)).sigma fun i =>
    changes (805*(x i : ℤ)) (D+40) (K-(D+30))

/-- The alignment is now absolute. The centre of the square is at
the original mark shifted by s i. Only the diagram through the last
row of the square is needed. -/
theorem Diagram.band_witness {x s : ℕ → ℕ} {N D K : ℕ}
    (p : Diagram x s N) (a : Position) (ha : a ∈ usable x s K N D) :
    ∃ h ∈ triples x K N, ∃ u < 51, ∃ v < 53, Covers s s a h u v := by
  obtain ⟨it,jm⟩ := mem_sigma.mp ha
  obtain ⟨early,late,future,past⟩ := (mem_filter.mp it).2
  obtain ⟨low,high,m⟩ := mem_changes.mp jm
  let b := s a.1+a.2-11
  have mark : Mark (scaled x s a.1) (s a.1+a.2) := by
    apply (shift_mark _ _ m.1).mp
    have e : scaled x s a.1 = 2^(s a.1)*(805*(x a.1 : ℤ)) := by
      unfold scaled aligned
      push_cast
      ring
    rw [e,upper,mul_comm,Int.mul_ediv_cancel _ (by positivity)]
    exact m
  have q : Diagram x s (a.1+25) :=
    ⟨fun i h => p.odd i (by omega),fun i j h l => p.mono i j h (by omega),
      fun i h => p.rise i (by omega),fun i h => p.step i (by omega)⟩
  have wit : ∃ t c, a.1 ≤ t+25 ∧ t ≤ a.1+25 ∧ b ≤ c+25 ∧ c ≤ b+27 ∧
      896 ≤ cell (aligned x s t) c := by
    by_contra! h
    have near := q.rectangle (b := b) early le_rfl (by unfold b; omega) h
    exact incompatible (B := 0) near (by simp [Approx,scaled]) (Nat.zero_le _)
      (by unfold b; omega) mark
  obtain ⟨t,c,lo,hi,l,r,bad⟩ := wit
  have st := p.mono t (a.1+25) hi late.le
  have ts := p.mono (a.1-25) t (by omega) (by omega)
  unfold b at l r
  have room : s t ≤ c := by omega
  have hitAt : hit (x t) (c-s t+7) = true := by
    apply (cell_hit _ _).mp
    unfold cell at *
    rwa [unalign x s t c room] at bad
  refine ⟨⟨t,c-s t+9⟩,mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩,
    a.1+25-t,by omega,s a.1+a.2+25-(c+9),by omega,?_⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by dsimp; omega,hitAt⟩
  · unfold Covers
    dsimp
    omega

/-- The bound is simultaneous over all bands, regardless of how
many columns the observer has requested. -/
theorem Diagram.usable_bound {x s : ℕ → ℕ} {N : ℕ} (p : Diagram x s N) (K D : ℕ) :
    (usable x s K N D).card ≤ cost x K N * (51*53) := cover_bound (p.band_witness)

end Collatz.Triples
