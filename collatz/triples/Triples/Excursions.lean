module

public import Triples.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large lifts give admissible excursions (Section 3)

The affine error over any subinterval is positive and bounded in
terms of the gaps alone. It ensures strict growth above the original
input when the prefix slope is at least one. At a repeated input the
same error is a positive integer multiple of that input. Large lifts
exclude this independently of prefix growth.
-/

@[expose] public section
namespace Collatz.Triples

variable {x s : ℕ → ℕ} {N : ℕ}

/-- A loose bound, uniform in the starting point of the interval. -/
theorem Diagram.affine (p : Diagram x s N) (a r : ℕ) (time : a+r ≤ N) :
    ∃ e : ℕ, aligned x s (a+r) = 3^r*aligned x s a+e ∧
      e < 4^r*2^(s N) ∧ (0 < r → 0 < e) := by
  induction r with
  | zero => exact ⟨0,by simp,by positivity,by omega⟩
  | succ r ih =>
    obtain ⟨e,eq,hi,_⟩ := ih (by omega)
    have le := Nat.pow_le_pow_right (by decide : 0 < 2)
      (p.mono (a+r) N (by omega) le_rfl)
    have high : 2^(s N) ≤ 4^r*2^(s N) := Nat.le_mul_of_pos_left _ (by positivity)
    refine ⟨3*e+2^(s (a+r)),?_,?_,fun _ => by positivity⟩
    · rw [← Nat.add_assoc,p.step _ (by omega),eq,pow_succ]
      ring
    · rw [pow_succ]
      linarith

/-- Sufficient prefix slopes imply a strict rise from the original
start, even in the equality case. -/
theorem Diagram.above (p : Diagram x s N) (start : s 0 = 0)
    (slopes : ∀ i, 0 < i → i ≤ N → 2^(s i) ≤ 3^i)
    (i : ℕ) (pos : 0 < i) (le : i ≤ N) : x 0 < x i := by
  obtain ⟨e,eq,_,large⟩ := p.affine 0 i (by omega)
  simp only [aligned,Nat.zero_add,start,pow_zero,one_mul] at eq
  have cmp := Nat.mul_le_mul_right (x 0) (slopes i pos le)
  exact Nat.lt_of_mul_lt_mul_left (show 2^(s i)*x 0 < 2^(s i)*x i by have := large pos; omega)

/-- A positive difference between two multiples of x is at least x. -/
private theorem repeated_bound {a b x e : ℕ} (eq : a*x = b*x+e) (pos : 0 < e) :
    x ≤ e := by
  have lt : b < a := Nat.lt_of_mul_lt_mul_right (by omega : b*x < a*x)
  have := Nat.mul_le_mul_right x (show b+1 ≤ a from lt)
  rw [Nat.add_mul,one_mul] at this
  omega

/-- The extra congruence at the initial row is convenient for the
common first gap of both templates. -/
theorem lift_excursion (s : ℕ → ℕ) (N K : ℕ) (start : s 0 = 0)
    (inc : ∀ i < N, s i < s (i+1))
    (slopes : ∀ i, 0 < i → i ≤ N → 2^(s i) ≤ 3^i)
    (pos : 0 < K) (z : ℤ) (odd : z%2 = 1) :
    ∃ x, Excursion x N ∧ Diagram x s N ∧ 3 ∣ x 0 ∧ Matches (x N) z K := by
  obtain ⟨x,p,big,mult,last⟩ := lift_diagram s N (4^N*2^(s N)) K inc pos z odd
  have ab := p.above start slopes
  have le : ∀ i ≤ N, x 0 ≤ x i := by
    intro i hi
    by_cases zero : i = 0
    · rw [zero]
    exact (ab i (by omega) hi).le
  have hp : 1 < x 0 := lt_of_le_of_lt (by positivity : 0 < 4^N*2^(s N)) big
  refine ⟨x,⟨⟨p.odd 0 (by omega),hp,fun i hi => hp.trans_le (le i hi.le),
    fun i hi => ⟨p.odd _ hi,_,Nat.sub_pos_of_lt (inc i hi),p.gap i hi⟩,
    ?_,le _ le_rfl⟩,ab⟩,p,mult,last⟩
  intro i j lt hi eq
  obtain ⟨e,aff,bound,positive⟩ := p.affine i (j-i) (by omega)
  rw [Nat.add_sub_of_le lt.le,aligned,aligned,← eq,← Nat.mul_assoc] at aff
  have low := repeated_bound aff (positive (by omega))
  have high := Nat.mul_le_mul_right (2^(s N))
    (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : j-i ≤ N))
  have := le i (by omega)
  omega

/-- If the first gap is one and the initial input is a multiple of
three, its residue modulo twelve is forced. -/
theorem Diagram.start_class (p : Diagram x s N) (start : s 0 = 0) (first : s 1 = 1)
    (time : 0 < N) (mult : 3 ∣ x 0) : x 0%12 = 3 := by
  have eq := p.gap 0 time
  have odd := p.odd 1 time
  rw [start,first] at eq
  norm_num at eq
  omega

end Collatz.Triples
