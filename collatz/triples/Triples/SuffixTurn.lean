module

public import Triples.Precision
public import Triples.Terminal
import Mathlib.Tactic.Linarith

/-!
# Every complete turn in the terminal interval (Section 7)

A single bounded visit controls every starting phase, even when it
occurs near the endpoint. Propagate first to the end of one turn,
then to the desired phase. Positivity and membership in the optimal
cycle also propagate forwards without any loss.
-/

@[expose] public section
namespace Collatz.Triples
open Grid

/-- A period at most B on the finite suffix starting at i. No extension of the
observed sequence is assumed. -/
structure Repeating (z : ℕ → ℤ) (s : ℕ → ℕ) (i p N B : ℕ) : Prop where
  room : i+p < N
  pos : 0 < p
  len : p ≤ B
  step : ∀ t, i ≤ t → t < N → SignedStep (z t) (z (t+1)) (s (t+1)-s t)
  rep : ∀ t, i ≤ t → t+p ≤ N → z t = z (t+p)
  visit : ∃ t, i ≤ t ∧ t < N ∧ |z t| ≤ 2^B

namespace Repeating
variable {z : ℕ → ℤ} {s : ℕ → ℕ} {i p N B : ℕ}

/-- Reduce any visit to the first complete turn. -/
theorem phase (r : Repeating z s i p N B) {t : ℕ} (ht : i ≤ t) (hn : t ≤ N) :
    ∃ a, i ≤ a ∧ a < i+p ∧ z t = z a := by
  by_cases low : t < i+p
  · exact ⟨t,ht,low,rfl⟩
  have pos := r.pos
  obtain ⟨a,ha,lt,e⟩ := r.phase (t := t-p) (by omega) (by omega)
  have f := r.rep (t-p) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at f
  exact ⟨a,ha,lt,f.symm.trans e⟩
termination_by t
decreasing_by omega

/-- Uniform magnitude allowance for a suffix with period at most B. -/
theorem bound (r : Repeating z s i p N B) {t : ℕ} (ht : i ≤ t) (hn : t ≤ N) :
    |z t| ≤ 2^(21*B) := by
  obtain ⟨v,hv,lt,small⟩ := r.visit
  obtain ⟨a,ha,la,ea⟩ := r.phase hv lt.le
  obtain ⟨b,hb,lb,eb⟩ := r.phase ht hn
  rw [ea] at small
  rw [eb]
  have room := r.room
  have len := r.len
  have grow : ∀ u w H : ℕ, i ≤ u → u ≤ w → w ≤ N → |z u| ≤ 2^H →
      |z w| ≤ 2^(H+10*(w-u)) := by
    intro u w H lo le top start
    induction w,le using Nat.le_induction with
    | base => simpa
    | succ w le ih =>
      have step := r.step w (by omega) top
      have odd : z w%2 = 1 := by
        have eq := step.eq
        obtain ⟨g,e⟩ := Nat.exists_eq_succ_of_ne_zero step.positive.ne'
        rw [e,pow_succ,mul_right_comm] at eq
        omega
      have e := congrArg abs step.eq
      rw [abs_mul,abs_of_pos (by positivity : (0 : ℤ) < 2^(s (w+1)-s w))] at e
      have mul := (le_mul_of_one_le_left (abs_nonneg (z (w+1)))
        (by exact one_le_pow₀ (by decide) : (1 : ℤ) ≤ 2^(s (w+1)-s w))).trans_eq e.symm
      rw [show H+10*(w+1-u) = 10+(H+10*(w-u)) by omega,pow_add]
      exact (mul.trans (signed_growth odd).2.le).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
  have start := grow a (i+p) B ha la.le room.le small
  rw [← r.rep i le_rfl room.le] at start
  exact (grow i b _ le_rfl hb (by omega) start).trans (pow_le_pow_right₀ (by decide) (by omega))

/-- Read one complete period as a signed return. The starting point can be any phase
with a full period still available. -/
theorem turn (r : Repeating z s i p N B) {a : ℕ} (ha : i ≤ a) (hn : a+p ≤ N) :
    SignedReturn (fromTime z a) (fromTime s a) p := by
  refine ⟨r.pos, (r.rep a ha hn).symm,?_⟩
  intro j hj
  exact r.step (a+j) (by omega) (by omega)

/-- A positive first phase stays positive. -/
theorem positive (r : Repeating z s i p N B) (start : 0 < z i) {a : ℕ}
    (ha : i ≤ a) (hn : a ≤ N) : 0 < z a := by
  induction a,ha using Nat.le_induction with
  | base => exact start
  | succ a ha ih =>
    have e := (r.step a ha hn).eq
    by_contra! neg
    linarith [ih (by omega),mul_nonpos_of_nonneg_of_nonpos
      (by positivity : (0 : ℤ) ≤ 2^(s (a+1)-s a)) neg]

/-- The distinguished cycle is forward invariant under the exact transition. -/
theorem optimal_next {u w : ℤ} {g : ℕ} (step : SignedStep u w g) (ok : optimal u = true) :
    optimal w = true := by
  obtain ⟨j,_,e⟩ := List.any_eq_true.mp ok
  have eq := beq_iff_eq.mp e
  subst u
  obtain ⟨_,odd,pos,rule,_⟩ := neg_checked j
  have wEq := (step.unique ⟨odd,pos,rule⟩).2
  apply List.any_eq_true.mpr
  refine ⟨(j+1)%12,List.mem_range.mpr (by omega),?_⟩
  simp [wEq,negRow]

/-- If the last input is outside the distinguished cycle, an earlier visit is
impossible by forward invariance. -/
theorem away (r : Repeating z s i p N B) (last : optimal (z (N-1)) = false)
    {a : ℕ} (ha : i ≤ a) (hn : a < N) : optimal (z a) = false := by
  by_contra! e
  have go : ∀ j, a ≤ j → j < N → optimal (z j) = true := by
    intro j le lt
    induction j,le using Nat.le_induction with
    | base => simpa using e
    | succ j le ih => exact optimal_next (r.step j (by omega) (by omega)) (ih (by omega))
  have := go (N-1) (by omega) (by omega)
  simp [last] at this

end Repeating
end Collatz.Triples
