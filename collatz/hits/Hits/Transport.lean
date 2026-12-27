module

public import Hits.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact integer transport along the final pattern

All four phase values have common denominator five. Their numerators
are 5, 23, 37 and 29. The construction below needs only these values,
the reference equations and the gap sums over trailing intervals.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

structure Pattern (s z : ℕ → ℕ) (t N : ℕ) : Prop where
  phase : ∀ i, t ≤ i → i ≤ N → z i = 5 ∨ z i = 23 ∨ z i = 37 ∨ z i = 29
  step : ∀ i, t ≤ i → i < N → 3*z i+5 = 2^(s (i+1)-s i)*z (i+1)
  top : s N ≤ s t+2*(N-t)
  bottom : ∀ i, t ≤ i → i ≤ N → 5*(N-i) ≤ 3*(s N-s i)+3

variable {x s z : ℕ → ℕ} {t N : ℕ}

theorem Pattern.transport (f : Pattern s z t N) (d : Diagram x s N)
    (i : ℕ) (lo : t ≤ i) (hi : i ≤ N) :
    3^(N-i)*(5*x i)+2^(s N-s i)*z N =
      2^(s N-s i)*(5*x N)+3^(N-i)*z i := by
  induction hi using Nat.decreasingInduction with
  | self => simp [Nat.add_comm]
  | of_succ j hj ih =>
    have h := ih (by omega)
    have a := f.step j lo hj
    have b := d.gap j hj
    have le := d.mono (j+1) N hj le_rfl
    have up := d.rise j hj
    rw [show N-j = N-(j+1)+1 by omega, pow_succ,
      show s N-s j = (s N-s (j+1))+(s (j+1)-s j) by omega,pow_add]
    let g := s (j+1)-s j
    let r := 3^(N-(j+1))
    have lhs := congrArg (fun u => r*(5*u)) b
    have rhs := congrArg (fun u => r*u) a
    have nextEq := congrArg (fun u => 2^g*u) h
    dsimp [g,r] at lhs rhs nextEq
    linarith only [lhs,rhs,nextEq]

theorem Pattern.entry (f : Pattern s z t N) (d : Diagram x s N)
    (p : Path x N) (len : 42 ≤ N-t) : 2^(s N-s t) ≤ 5*x t := by
  have eq := f.transport d t le_rfl (by omega)
  let m := 2^(s N-s t)
  have e : 5*x t ≡ z t [MOD m] := by
    apply Nat.ModEq.cancel_left_of_coprime (((show Nat.Coprime 2 3 by decide).pow_left
      (s N-s t)).pow_right (N-t))
    change (3^(N-t)*(5*x t)) % m = (3^(N-t)*z t) % m
    change _ + m*z N = m*(5*x N)+_ at eq
    simpa only [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left] using
      congrArg (· % m) eq
  have a := f.phase t le_rfl (by omega)
  have b := f.bottom t le_rfl (by omega)
  have huge : 64 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ s N-s t)
  have live := p.live t (by omega)
  by_contra! h
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega : z t < m)] at e
  omega

theorem Pattern.inside (f : Pattern s z t N) (d : Diagram x s N)
    (p : Path x N) (i : ℕ) (lo : t ≤ i) (hi : i ≤ N) : x 0 ≤ 2^50*x i := by
  have eq := f.transport d i lo hi
  have a := f.phase N (by omega) le_rfl
  have b := f.bottom i lo hi
  have q : 3^(N-i) ≤ 2^(s N-s i)*2 := by
    rw [← pow_succ]
    by_contra! h
    have bad : Triples.slope*(N-i:ℕ) < ((s N-s i+1:ℕ):ℝ) := by
      have l : (5:ℝ)*(N-i:ℕ) ≤ 3*((s N-s i:ℕ):ℝ)+3 := by exact_mod_cast b
      have w := mul_le_mul_of_nonneg_right slope_range.2.le
        (Nat.cast_nonneg (α := ℝ) (N-i))
      rw [Nat.cast_add,Nat.cast_one]
      by_cases e : N-i = 0
      · rw [e] at h; simp at h
      have pos : 0 < ((N-i:ℕ):ℝ) := by positivity
      linarith
    have contra := (power_compare _ _).mp h.le
    exact bad.not_ge contra
  have u := Nat.mul_le_mul_right (5*x i) q
  have v := Nat.mul_le_mul_left (2^(s N-s i)) (show z N ≤ 37 by omega)
  have cmp : 5*x N ≤ 2*(5*x i)+37 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(s N-s i))
    rw [mul_add]
    rw [mul_assoc] at u
    omega
  have := p.live i hi
  have := p.endpoint
  omega

end Collatz.Hits
