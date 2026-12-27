module

public import Triples.Cells
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # The finite lifting lemmas of Paper V

Extracted from Compression, Diagram, Digits, Lift and Excursions in
Collatz.Triples. Only the finite statements are needed here. This
avoids importing the asymptotic argument and its separate toolchain.
-/

@[expose] public section
namespace Collatz.Triples
/-- Agreement of the low H bits of an odd input with the rational z/805.
The denominator is odd, so it is a unit at every positive precision. -/
def Matches (x : ℕ) (z : ℤ) (H : ℕ) : Prop :=
  805*(x : ℤ) ≡ z [ZMOD 2^H]

/-- Discard the high bits of a match when two representatives were obtained at
different precisions. -/
theorem Matches.lower {x : ℕ} {z : ℤ} {H L : ℕ} (h : Matches x z H) (le : L ≤ H) :
    Matches x z L := Int.ModEq.of_dvd (pow_dvd_pow _ le) h

/-- The gap form of the aligned recurrence is useful when subtracting
the initial offset. -/
theorem Diagram.gap {x s : ℕ → ℕ} {T : ℕ} (p : Diagram x s T)
    (i : ℕ) (hi : i < T) : 3*x i+1 = 2^(s (i+1)-s i)*x (i+1) := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ)^(s i))
  rw [← Nat.mul_assoc _ (2^_),← pow_add,Nat.add_sub_of_le (p.rise i hi).le]
  have e := p.step i hi
  unfold aligned at e
  rw [e]
  ring

/-- Build an aligned diagram from exact local gap equations. -/
theorem diagram_of_gaps {x s : ℕ → ℕ} {T : ℕ}
    (odd : x 0%2 = 1)
    (gaps : ∀ i < T, x (i+1)%2 = 1 ∧ s i < s (i+1) ∧
      3*x i+1 = 2^(s (i+1)-s i)*x (i+1)) : Diagram x s T := by
  constructor
  · intro i hi
    cases i with
    | zero => exact odd
    | succ i => exact (gaps i hi).1
  · intro i j le hj
    induction j, le using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (gaps j hj).2.1.le
  · exact fun i hi => (gaps i hi).2.1
  · intro i hi
    obtain ⟨_,lt,eq⟩ := gaps i hi
    unfold aligned
    calc
      _ = 2^(s i)*(2^(s (i+1)-s i)*x (i+1)) := by
        rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le lt.le]
      _ = _ := by rw [← eq]; ring


/-- Numerator after removing one bit. -/
def strip (q a : ℤ) := (a-q*(a%2))/2

/-- Numerator after removing i bits, retaining the same denominator. -/
def tail (q a : ℤ) : ℕ → ℤ
  | 0 => a
  | i+1 => strip q (tail q a i)

/-- The three lowest bits are ones just when a is congruent to −q
modulo eight. This also applies to signed numerators. -/
def score (q a : ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => score q a k + if 2 ≤ k ∧ tail q a (k-2)%8 = (-q)%8 then 1 else 0

/-- The subtracted bit is chosen to make the division exact. -/
theorem strip_eq {q : ℤ} (odd : q%2 = 1) (a : ℤ) :
    2*strip q a = a-q*(a%2) := by
  unfold strip
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> simp only [mul_zero,mul_one] <;> omega

/-- Agreement at the current bit and at all remaining positions. -/
theorem strip_matches {q a : ℤ} {x k : ℕ} (odd : q%2 = 1)
    (matchAt : q*x ≡ a [ZMOD 2^(k+1)]) :
    q*((x/2 : ℕ) : ℤ) ≡ strip q a [ZMOD 2^k] := by
  have two : (q*x)%2 = a%2 := Int.ModEq.of_dvd (dvd_pow_self _ (by omega)) matchAt
  rw [Int.mul_emod,odd] at two
  have low : (x : ℤ)%2 = a%2 := by omega
  have decomp : (x : ℤ) = 2*((x/2 : ℕ) : ℤ)+a%2 := by omega
  apply Int.ModEq.mul_left_cancel' (by decide : (2 : ℤ) ≠ 0)
  rw [← pow_succ']
  have eq : (2 : ℤ)*(q*((x/2 : ℕ) : ℤ)) = q*x-q*(a%2) := by
    conv => rhs; lhs; rhs; rw [decomp]
    ring
  rw [eq,strip_eq odd]
  exact matchAt.sub_right _

/-- Transfer a match to a cut i bits above the input. -/
theorem tail_matches {q a : ℤ} {x k : ℕ} (odd : q%2 = 1)
    (matchAt : q*x ≡ a [ZMOD 2^k]) (i : ℕ) (le : i ≤ k) :
    q*((x/2^i : ℕ) : ℤ) ≡ tail q a i [ZMOD 2^(k-i)] := by
  induction i with
  | zero => simpa [tail]
  | succ i ih =>
    have prev := ih (by omega)
    rw [show k-i = k-(i+1)+1 by omega] at prev
    rw [tail,pow_succ (2 : ℕ),← Nat.div_div_eq_div_mul]
    exact strip_matches odd prev

/-- Odd factors can be cancelled modulo eight. -/
private theorem cancel_eight {q y : ℤ} (odd : q%2 = 1) :
    (q*y)%8 = (-q)%8 ↔ y%8 = 7 := by
  have h : (-q)%8 = (-(q%8))%8 := by omega
  rw [Int.mul_emod,h]
  rcases (show q%8 = 1 ∨ q%8 = 3 ∨ q%8 = 5 ∨ q%8 = 7 by omega) with e | e | e | e <;>
    rw [e] <;> omega

/-- Read the window at i as a residue modulo eight after discarding the i lower bits.
The three required bits give residue seven. -/
theorem hit_iff (x i : ℕ) : hit x i = true ↔ x/2^i%8 = 7 := by
  simp only [hit,Bool.and_eq_true,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,
    pow_add,← Nat.div_div_eq_div_mul]
  norm_num
  omega

/-- Every measured start is counted exactly once in the signed test. -/
theorem score_eq {q a : ℤ} {x k : ℕ} (odd : q%2 = 1)
    (matchAt : q*x ≡ a [ZMOD 2^k]) : copies x k = score q a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies,score,ih (Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_succ k)) matchAt)]
    by_cases h : 2 ≤ k
    · have eq : (q*((x/2^(k-2) : ℕ) : ℤ))%8 = tail q a (k-2)%8 :=
        Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ k+1-(k-2)))
          (tail_matches odd matchAt (k-2) (by omega))
      have iff : tail q a (k-2)%8 = (-q)%8 ↔ hit x (k-2) = true := by
        rw [← eq,cancel_eight odd,hit_iff]
        omega
      simp only [iff]
    · simp [h]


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

/-- If the first gap is one and the initial input is a multiple of
three, its residue modulo twelve is forced. -/
theorem Diagram.start_class (p : Diagram x s N) (start : s 0 = 0) (first : s 1 = 1)
    (time : 0 < N) (mult : 3 ∣ x 0) : x 0%12 = 3 := by
  have eq := p.gap 0 time
  have odd := p.odd 1 time
  rw [start,first] at eq
  norm_num at eq
  omega

open Real
noncomputable def slope : ℝ := log 3 / log 2
theorem slope_bounds : 19/12 < slope ∧ slope < 5/3 := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  have a := log_lt_log (by positivity) (by norm_num : (2 : ℝ)^19 < 3^12)
  have b := log_lt_log (by positivity) (by norm_num : (3 : ℝ)^3 < 2^5)
  rw [log_pow,log_pow] at a b
  unfold slope
  rw [lt_div_iff₀ lp,div_lt_iff₀ lp]
  norm_num at a b
  constructor <;> linarith

/-- Sufficient prefix slopes imply a strict rise from the original
start, even in the equality case. -/
theorem Diagram.above (p : Diagram x s N) (start : s 0 = 0)
    (slopes : ∀ i, 0 < i → i ≤ N → 2^(s i) ≤ 3^i)
    (i : ℕ) (pos : 0 < i) (le : i ≤ N) : x 0 < x i := by
  obtain ⟨e,eq,_,large⟩ := p.affine 0 i (by omega)
  simp only [aligned,Nat.zero_add,start,pow_zero,one_mul] at eq
  have cmp := Nat.mul_le_mul_right (x 0) (slopes i pos le)
  exact Nat.lt_of_mul_lt_mul_left (show 2^(s i)*x 0 < 2^(s i)*x i by have := large pos; omega)

end Collatz.Triples
