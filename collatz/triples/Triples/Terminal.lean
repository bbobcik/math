module

public import Triples.Packing
import Mathlib.Tactic.Linarith

/-!
# Uniform terminal cycles, at a prescribed large scale (Section 7)

Use the fixed small scale with error 1/4 to bound the period. A
second small scale with error 1/E controls the number of inputs
preceding the periodic part. Only the latter depends on E.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- The selected suffix is periodic through the endpoint. The bounds
B and 2^B on the period and a visited magnitude do not depend on E. -/
structure Terminal (x s : ℕ → ℕ) (N H E B : ℕ) : Prop where
  cycle : ∃ (z : ℕ → ℤ) (i p : ℕ),
    E*(i+p) ≤ 6*N ∧ i+p < N ∧ 0 < p ∧ p ≤ B ∧
    (∀ t, i ≤ t → t ≤ N → Matches (x t) (z t) H) ∧
    (∀ t, i ≤ t → t < N → SignedStep (z t) (z (t+1)) (s (t+1)-s t)) ∧
    (∀ t, i ≤ t → t+p ≤ N → z t = z (t+p)) ∧
    (∀ a b, i ≤ a → a < b → b < i+p → z a ≠ z b) ∧
    ∃ t, i ≤ t ∧ t < N ∧ |z t| ≤ 2^B

/-- A fixed scale produces a small exceptional set. -/
private theorem scale_visits {β c : ℝ} {M : ℕ} (hb : 0 < β) (hc : 0 < c)
    (localEstimate : LocalBound β c M) (E : ℕ) :
    ∃ r : ℕ, 0 < r ∧ M ≤ r ∧
      ∀ (N K m a : ℕ) (x s : ℕ → ℕ), Diagram x s N → Suffix x s N K m a →
      256*m ≤ K → r ≤ m → cost x K N ≤ 2*N →
      ∃ I : Finset ℕ, E*I.card ≤ N ∧ ∀ t, a+2*m ≤ t → t < N → t ∉ I →
        |representative (x t) (5*m) (K/2)| ≤ 2^(5*r) := by
  obtain ⟨r,rp,big,scale⟩ := fixed_scale hb hc M E
  refine ⟨r,rp,big,?_⟩
  intro N K m a x s p path wide small cheap
  refine ⟨_,path.few_large localEstimate p wide rp big small scale cheap,?_⟩
  intro t le hi good
  exact le_of_not_gt fun h => good (mem_filter.mpr ⟨mem_range.mpr hi,le,h⟩)

/-- The finite criterion for a single cycle. First choose the bound
B. Only after E has been specified do we choose the onset R. -/
theorem terminal_at_scale {β : ℝ} (hb : 0 < β) (hb1 : β < 1) :
    ∃ (B : ℕ) (c : ℝ), 0 < c ∧ ∀ E : ℕ, 32 ≤ E → ∃ R : ℕ,
    ∀ (N K m : ℕ) (x s : ℕ → ℕ), R ≤ m → 8*E*m ≤ N → 256*E*m ≤ K →
      (2 : ℝ)*N < c*mass β m → Diagram x s N → s N ≤ 2*N → cost x K N ≤ 2*N →
      Terminal x s N (K/2) E B := by
  obtain ⟨M,c,hc,bound⟩ := block_compression hb hb1
  have localEstimate : LocalBound β c M := bound
  -- The coarse scale fixes the period bound once and for all. Only the finer scale
  -- below may depend on the requested error.
  obtain ⟨r,rp,_,coarse⟩ := scale_visits hb hc localEstimate 4
  refine ⟨5*r+4*capacity (5*r),c,hc,?_⟩
  intro E ep
  obtain ⟨v,vp,big,fine⟩ := scale_visits hb hc localEstimate E
  refine ⟨r+v+capacity (5*r)+capacity (5*v),?_⟩
  intro N K m x s size time wide large p divs cheap
  have pos : 0 < m := by omega
  have high : 256*m ≤ K := by linarith only [wide,Nat.mul_le_mul_right m ep]
  have low : 8*m ≤ N := by linarith only [time,Nat.mul_le_mul_right m ep]
  obtain ⟨a,early,path⟩ := wide_path localEstimate p divs (by omega) pos
    (by omega) time wide (lt_of_le_of_lt (by exact_mod_cast cheap) large)
  let z := fun i => representative (x i) (5*m) (K/2)
  have det : Determined z (a+2*m) N := by
    intro i j lo lt hi eq
    unfold z at eq
    have left := path.steps i (by omega) (by omega)
    rw [eq] at left
    exact (left.unique (path.steps j (by omega) hi)).2
  obtain ⟨I,miss,small⟩ := fine N K m a x s p path high (by omega) cheap
  have cap := Nat.mul_le_mul_left E (show capacity (5*v) ≤ m by omega)
  have total : E*(a+2*m+I.card+capacity (5*v)) ≤ 6*N := by
    linarith only [cap,time,early,miss]
  have room : a+2*m+I.card+capacity (5*v) < N := by
    have := Nat.mul_le_mul_right (a+2*m+I.card+capacity (5*v)) ep
    omega
  -- Repetition among the fine representatives gives an early return. Its period may
  -- still depend on the error parameter.
  obtain ⟨i,q,turn,le⟩ := first_turn det small room
  have start := turn.start
  have fast := (Nat.mul_le_mul_left E le).trans total
  have short : 4*(i+q) ≤ N := by
    have := Nat.mul_le_mul_right (i+q) ep
    omega
  -- Use the frequent coarse visits inside the repeating part to replace that period
  -- bound by one independent of the error.
  obtain ⟨J,few,tiny⟩ := coarse N K m a x s p path high (by omega) cheap
  obtain ⟨len,t,l,h,mag⟩ := turn.bounded short few (by omega) tiny
  exact ⟨z,i,q,fast,turn.stop,turn.positive,by omega,
    fun j hj endj => (path.good j (by omega) endj).spec.2,
    fun j hj endj => path.steps j (by omega) endj,turn.repeats,
    fun b d left => turn.distinct b d (by omega),t,l,h,
    mag.trans (pow_le_pow_right₀ (by decide) (by omega))⟩

end Collatz.Triples
