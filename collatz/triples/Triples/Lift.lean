module

public import Triples.Diagram
public import Triples.Digits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Realizing prescribed gaps by positive inputs (Section 3)

Work backwards from the last required residue. At each step three
is a unit modulo the enlarged power of two. At the initial row we
may additionally require a multiple of three. No bound on the size
of the positive lift enters the observation.
-/

@[expose] public section
namespace Collatz.Triples

/-- Solve one odd linear congruence with an arbitrarily large
nonnegative unknown. -/
theorem solve_odd {q : ℕ} (unit : q.Coprime 2) (z : ℤ) (L K : ℕ) (pos : 0 < K) :
    ∃ x : ℕ, L < x ∧ (q : ℤ)*x ≡ z [ZMOD 2^K] := by
  obtain ⟨u,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime (unit.pow_right K)
    (one_lt_pow₀ (by decide) pos.ne')
  have e : (q : ℤ)*u ≡ 1 [ZMOD 2^K] := by
    change ((q : ℤ)*u)%2^K = 1%2^K
    have h : (1 : ℤ)%2^K = 1 := Int.emod_eq_of_lt (by decide)
      (one_lt_pow₀ (by decide) pos.ne')
    rw [h]
    exact_mod_cast inv
  let a := (u : ℤ)*z
  let b := a%2^K + 2^K*((L : ℤ)+1)
  have big : (L : ℤ) < b := by
    have := Int.emod_nonneg a (by positivity : (2 : ℤ)^K ≠ 0)
    have h := le_mul_of_one_le_left (by positivity : 0 ≤ (L : ℤ)+1)
      (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := K))
    unfold b
    omega
  have eq : b ≡ a [ZMOD 2^K] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨a/2^K-((L : ℤ)+1),?_⟩
    unfold b
    linarith [Int.emod_add_mul_ediv a (2^K)]
  refine ⟨b.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  apply (eq.mul_left (q : ℤ)).trans
  unfold a
  rw [← mul_assoc]
  simpa only [one_mul] using e.mul_right z

/-- An odd positive-word residue at the next row forces both the
divisibility and exactness of the prescribed number of halvings. -/
private theorem divide_lift {x g K : ℕ} {z : ℤ} (pos : 0 < K) (odd : z%2 = 1)
    (eq : 805*(3*(x : ℤ)+1) ≡ 2^g*z [ZMOD 2^(g+K)]) :
    ∃ y : ℕ, 3*x+1 = 2^g*y ∧ y%2 = 1 ∧ Matches y z K := by
  have h := Int.ModEq.of_dvd (pow_dvd_pow _ (show g ≤ g+K by omega)) eq
  have dvd := h.dvd_iff.mpr (dvd_mul_right _ _)
  have dn : 2^g ∣ 805*(3*x+1) := by exact_mod_cast dvd
  have cop := (show Nat.Coprime 2 805 by decide).pow_left g
  obtain ⟨y,e⟩ := cop.dvd_of_dvd_mul_left dn
  have ee : 3*(x : ℤ)+1 = 2^g*(y : ℤ) := by exact_mod_cast e
  rw [ee,mul_left_comm,pow_add] at eq
  have m : Matches y z K := Int.ModEq.mul_left_cancel' (by positivity) eq
  have parity : 805*(y : ℤ)%2 = z%2 := m.lower (show 1 ≤ K by omega)
  exact ⟨y,e,by omega,m⟩

/-- The gap schedule is given by its cumulative sums. The last row
is free to have any prescribed odd numerator modulo 2^K. -/
theorem lift_diagram (s : ℕ → ℕ) (N L K : ℕ)
    (inc : ∀ i < N, s i < s (i+1)) (pos : 0 < K) (z : ℤ) (odd : z%2 = 1) :
    ∃ x, Diagram x s N ∧ L < x 0 ∧ 3 ∣ x 0 ∧ Matches (x N) z K := by
  induction N generalizing z K with
  | zero =>
    obtain ⟨u,large,e⟩ := solve_odd (q := 2415) (by decide) z L K pos
    have m : Matches (3*u) z K := by
      unfold Matches
      push_cast
      rw [show (805 : ℤ)*(3*u) = (2415 : ℕ)*(u : ℤ) by push_cast; ring]
      exact e
    have parity : 805*((3*u : ℕ) : ℤ)%2 = z%2 := m.lower (show 1 ≤ K by omega)
    rw [Int.mul_emod] at parity
    norm_num at parity
    exact ⟨fun _ => 3*u,diagram_of_gaps (x := fun _ => 3*u) (by omega) (by simp),Nat.lt_of_lt_of_le large (Nat.le_mul_of_pos_left u (by decide)),
      dvd_mul_right _ _,m⟩
  | succ n ih =>
    let g := s (n+1)-s n
    have gp : 0 < g := Nat.sub_pos_of_lt (inc n (by omega))
    obtain ⟨v,_,eq⟩ := solve_odd (q := 3) (by decide) (2^g*z-805) 0 (g+K) (by omega)
    have even : (2 : ℤ)^g*z%2 = 0 :=
      Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self _ gp.ne') _)
    have parity : (3 : ℤ)*v%2 = (2^g*z-805)%2 :=
      Int.ModEq.of_dvd (dvd_pow_self _ (by omega)) eq
    obtain ⟨x,p,big,mult,m⟩ := ih (fun i h => inc i (by omega))
      (K := g+K) (by omega) v (by omega)
    have raw : 805*(3*(x n : ℤ)+1) ≡ 2^g*z [ZMOD 2^(g+K)] := by
      rw [show (805 : ℤ)*(3*x n+1) = 3*(805*x n)+805 by ring]
      simpa using ((Int.ModEq.mul_left 3 m).trans eq).add_right 805
    obtain ⟨y,step,par,last⟩ := divide_lift pos odd raw
    let w := fun i => if i ≤ n then x i else y
    refine ⟨w,diagram_of_gaps (by simpa [w] using p.odd 0 (by omega)) ?_,
      by simpa [w],by simpa [w],by simpa [w] using last⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact ⟨by simpa [w] using par,inc _ hi,by simpa [w,g] using step⟩
    · have h : i+1 ≤ n := lt
      simp only [w,ite_eq_left lt.le,ite_eq_left h]
      exact ⟨p.odd _ h,inc _ hi,p.gap _ lt⟩

end Collatz.Triples
