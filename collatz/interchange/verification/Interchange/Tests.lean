module

public import Interchange.Rejection

/-! Two tests at a new scale. A start near the end of one block
must reach the boundary without dropping too far. The whole block
after that boundary rules out survival from the wider range.
The candidate lists may use the already revealed prefix. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Classical

structure Tests (R : ℕ) where
  a : ℤ
  b : ℤ
  narrow : Word → List Trial
  wide : Word → List Trial
  nsize : ∀ x, (narrow x).length ≤ 2^(16*R)
  wsize : ∀ x, (wide x).length ≤ 2^(300*R)
  nlow : ∀ x, ∀ t ∈ narrow x, a-R ≤ t.k
  wlow : ∀ x, ∀ t ∈ wide x, b-↑(130*R:ℕ) ≤ t.k

namespace Tests

variable {R : ℕ} (T : Tests R)
/-- The integer i counts whole old blocks, measured from the
beginning of the new one. -/
def falls (x : Word) (i : ℕ) (w : Word) :=
  ∃ t ∈ T.narrow (x ++ w.take (R*i)), (t.advance (w.drop (R*i))).k < T.a-128*R

def slip (x w : Word) := ∃ i ∈ List.range (blocks R), T.falls x i w

def lasts (x w : Word) := ∃ t ∈ T.wide x, survives T.b (R*8) t w

def pass (x w : Word) := ¬ (tiny R w ∨ T.slip x w ∨ T.lasts x w)

variable {d : ℝ} {next : Word → Law} (s : Scale R d next)
include s

theorem falls_cost (x : Word) (i : ℕ) (hi : i ≤ blocks R) :
    rare (2*R) ((Law.chain next x (blocks R)).prob (T.falls x i)) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  rw [hj,Law.prob,Law.chain_add]
  unfold rare
  rw [← Law.mul]
  apply Law.upper
  intro u hu
  have len := Law.chain_length s.law x i u hu
  dsimp only [falls]
  rw [← len]
  simp only [List.take_left,List.drop_left]
  apply rare.cover (Law.chain next (x++u) j) (T.narrow (x++u))
    (fun t v => (t.advance v).k < T.a-128*R)
    (r := 16*R) (t := 63*R) (T.nsize _) (by omega)
  intro t ht
  have low := T.nlow _ _ ht
  exact s.boundary _ _ (by omega)

theorem loss (x : Word) :
    (Law.chain next x (blocks R)).prob (fun w => ¬ T.pass x w) ≤ d/10 := by
  let D := Law.chain next x (blocks R)
  have size := s.size
  have n : blocks R ≤ 2^R :=
    (Nat.le_mul_of_pos_left _ (show 0 < R by omega)).trans (span_pow size)
  have sl : D.prob (T.slip x) ≤ d/30 := by
    apply s.enough _ (D.range _).1
    apply rare.cover D (List.range (blocks R)) (T.falls x) (r := R) (t := 2*R)
      (by simpa using n) (by omega)
    exact fun i hi => T.falls_cost s x i (List.mem_range.mp hi).le
  have la : D.prob (T.lasts x) ≤ d/30 := by
    apply s.enough _ (D.range _).1
    apply rare.cover D (T.wide x) (survives T.b (R*8)) (r := 300*R) (t := 301*R)
      (T.wsize x) (by omega)
    exact fun t ht => s.survival x (T.wlow x t ht)
  simp only [pass,not_not]
  apply (D.union _ _).trans
  have tinyCost : D.prob (tiny R) ≤ d/30 := s.tiny_prob x
  linarith only [tinyCost,sl,la,D.union (T.slip x) (T.lasts x)]

def upgrade (x : Word) : Law :=
  (Law.chain next x (blocks R)).keep (T.pass x)
    (accepted (T.loss s x) (by linarith [s.small]))

theorem upgraded : Scale (span R) (d/10) (T.upgrade s) := by
  have size := s.size
  have large := span_lb size
  have pos := s.pos
  have small := s.small
  refine ⟨by omega,by linarith,by linarith,?_,?_⟩
  · have cmp : 10*(R:ℝ) ≤ span R := by exact_mod_cast (show 10*R ≤ span R by omega)
    nlinarith only [mul_le_mul_of_nonneg_right cmp pos.le,s.gain]
  · intro x
    have ctr := Law.group s.law (by omega) pos.le (by linarith) x (blocks R)
      (by by_contra! h; have : span R = 0 := by rw [span,show blocks R = 0 by omega,mul_zero]
          omega)
    apply Contracts.decrease (Contracts.condition (e := d/10) ctr (by linarith)
      (T.loss s x) (by linarith) (by nlinarith) (accepted (T.loss s x) (by linarith)))
      <;> linarith

end Tests
end Collatz.Interchange
