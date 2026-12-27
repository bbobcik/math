module

public import Hits.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The input sizes in Section 5

The proof bounds the accumulated affine error before entry directly.
It uses only the prefix weights, the score bounds and exact transport.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

variable {x s z : ℕ → ℕ} {t N K : ℕ}

/-- The two consequences of the prefix score and weight estimates
before and at the first match. -/
structure Entry (s : ℕ → ℕ) (t : ℕ) : Prop where
  early : ∀ i ≤ t, 3*s i ≤ 4*i+150
  last : 3*s t ≤ 4*t+120

private theorem early_power (e : Entry s t) (i : ℕ) (hi : i ≤ t) :
    2^s i ≤ 3^i * 2^50 := by
  have cmp : s i ≤ clock i+50 := by
    have low := Nat.lt_floor_add_one (Triples.slope*i)
    change _ < (clock i:ℝ)+1 at low
    have a := mul_le_mul_of_nonneg_right slope_range.1.le (Nat.cast_nonneg (α := ℝ) i)
    have b : 4*i < 3*clock i+3 := by
      exact_mod_cast (show 4*(i:ℝ) < 3*clock i+3 by linarith)
    have := e.early i hi
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) cmp
  rw [pow_add,clock_eq] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.log2_self_le (by positivity)))

theorem Entry.before (e : Entry s t) (d : Diagram x s N) (zero : s 0 = 0)
    (ht : t ≤ N) (i : ℕ) (hi : i ≤ t) : x 0 ≤ 2^50*x i := by
  obtain ⟨a,h,_,_⟩ := d.affine 0 i (by omega)
  simp only [aligned,Nat.zero_add,zero,pow_zero,one_mul] at h
  have u := Nat.mul_le_mul_right (x i) (early_power e i hi)
  rw [mul_assoc] at u
  exact Nat.le_of_mul_le_mul_left (by omega : 3^i*x 0 ≤ 3^i*(2^50*x i)) (by positivity)

/-- Each added unit costs at most 2^50 in the initial scale. -/
private theorem error_bound (e : Entry s t) (d : Diagram x s N) (zero : s 0 = 0)
    (ht : t ≤ N) (i : ℕ) (hi : i ≤ t) :
    aligned x s i ≤ 3^i*(x 0+i*2^50) := by
  induction i with
  | zero => simp [aligned,zero]
  | succ i ih =>
    rw [d.step i (by omega),pow_succ]
    have h := ih (by omega)
    have a := early_power e i (by omega)
    rw [Nat.succ_mul]
    linarith only [h,a,show 0 ≤ (3:ℕ)^i by omega]

private theorem slack (n : ℕ) (long : 500 ≤ n) : n*2^50 ≤ 2^(3*n/8) := by
  let k := 3*n/8-50
  have low : 10 ≤ k := by unfold k; omega
  have grows (i : ℕ) (hi : 10 ≤ i) : 8*i ≤ 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i h ih => rw [pow_succ]; omega
  have small : n ≤ 8*k := by unfold k; omega
  have u := Nat.mul_le_mul_right (2^50) (small.trans (grows k low))
  rw [← pow_add,show k+50 = 3*n/8 by unfold k; omega] at u
  exact u

theorem Entry.large (e : Entry s t) (d : Diagram x s N) (zero : s 0 = 0)
    (p : Path x N) (long : 500 ≤ N) (ht : t ≤ N) (f : Pattern s z t N)
    (divs : clock N ≤ s N) : 2^(3*N/8) ≤ x 0 := by
  have low := Nat.lt_floor_add_one (Triples.slope*N)
  change _ < (clock N:ℝ)+1 at low
  have a := mul_le_mul_of_nonneg_right slope_range.1.le (Nat.cast_nonneg (α := ℝ) N)
  have size : 19*N < 12*clock N+12 := by
    exact_mod_cast (show 19*(N:ℝ) < 12*clock N+12 by linarith)
  have b := f.top
  have c := e.last
  have len : 126 ≤ N-t := by omega
  have entry := f.entry d p (by omega)
  have upper := error_bound e d zero ht t le_rfl
  have align : 2^s N ≤ 5*aligned x s t := by
    have u := Nat.mul_le_mul_left (2^s t) entry
    rw [← pow_add,Nat.add_sub_of_le (d.mono t N ht le_rfl)] at u
    unfold aligned
    linarith only [u]
  have margin : clock t+1+(3*N/8+4) ≤ s N := by
    have u := mul_le_mul_of_nonneg_right slope_range.1.le
      (sub_nonneg.mpr (Nat.cast_le.mpr ht : (t:ℝ) ≤ N))
    have v : (clock t:ℝ) ≤ Triples.slope*t :=
      Nat.floor_le (mul_nonneg (by linarith [slope_range.1]) (by positivity))
    have m : (t:ℝ)+126 ≤ N := by exact_mod_cast (show t+126 ≤ N by omega)
    have h : 12*clock t+19*N < 12*clock N+12+19*t := by
      exact_mod_cast (show 12*(clock t:ℝ)+19*N < 12*clock N+12+19*t by linarith)
    omega
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) margin
  rw [pow_add 2 (clock t+1)] at v
  have w : 3^t < 2^(clock t+1) := by rw [clock_eq]; exact Nat.lt_log2_self
  have left := (Nat.mul_le_mul_right _ w.le).trans (v.trans align)
  have cmp : 2^(3*N/8+4) ≤ 5*(x 0+t*2^50) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^t)
    linarith only [left,upper]
  rw [pow_add] at cmp
  have := (Nat.mul_le_mul_right _ ht).trans (slack N long)
  omega

/-- Prefix weight R, expressed in terms of the cumulative clock and score. -/
def weight (x s : ℕ → ℕ) (i : ℕ) : ℤ := 10*score x s i+3*(s i:ℤ)-4*i

theorem of_weights (nonneg : 0 ≤ score x s N)
    (weights : ∀ i ≤ t, weight x s i ≤ 110)
    (remainder : ∀ i ≤ t, score x s N-score x s i ≤ 4)
    (tail : score x s N-score x s t ≤ 1) : Entry s t := by
  constructor
  · intro i hi
    have := weights i hi
    have := remainder i hi
    unfold weight at *
    omega
  have := weights t le_rfl
  unfold weight at *
  omega

/-- Under the prefix estimates, the absence of a match bounds the
length. This deduction imposes no restrictions on previous dips. -/
theorem short_without_match (p : 0 < N) (wide : 49 ≤ K)
    (few : count x K N ≤ target N)
    (nonneg : 0 ≤ score x s N) (upper : score x s N ≤ 4)
    (free : weight x s N ≤ 110) : N ≤ 163 := by
  have low := Nat.lt_floor_add_one (Triples.slope*N)
  change _ < (clock N:ℝ)+1 at low
  have a := mul_le_mul_of_nonneg_right slope_range.1.le (Nat.cast_nonneg (α := ℝ) N)
  have size : 19*N < 12*clock N+12 := by
    exact_mod_cast (show 19*(N:ℝ) < 12*clock N+12 by linarith)
  have := split_clock p
  have := mono x N wide
  unfold weight at free
  unfold score at *
  omega

/-- The uniform conclusions from the local estimates at the first
match. Both large-input hypotheses of the sign lemma are discharged. -/
theorem matched (d : Diagram x s N) (zero : s 0 = 0)
    (p : Path x N) (long : 500 ≤ N) (wide : 49 ≤ K)
    (few : count x K N ≤ target N)
    (ht : t ≤ N) (f : Pattern s z t N)
    (nonneg : 0 ≤ score x s N) (upper : score x s N ≤ 1)
    (weights : ∀ i ≤ t, weight x s i ≤ 110)
    (remainder : ∀ i ≤ t, score x s N-score x s i ≤ 4)
    (tail : score x s N-score x s t ≤ 1) :
    count x K N = target N ∧ count x 49 N = target N ∧
    s N = clock N ∧ score x s N = 1 ∧ 2^(3*N/8) ≤ x 0 ∧
    ∀ i < N, x 0 ≤ 2^50*x i := by
  have entry := of_weights nonneg weights remainder tail
  have divs : clock N ≤ s N := by
    have := split_clock (by omega : 0 < N)
    have := mono x N wide
    unfold score at upper
    omega
  have large := entry.large d zero p long ht f divs
  have high (i : ℕ) (hi : i < N) : x 0 ≤ 2^50*x i := by
    rcases le_total i t with a|a
    · exact entry.before d zero ht i a
    exact f.inside d p i a hi.le
  obtain ⟨a,b,c,q⟩ := long_squeeze p long wide few d zero large high upper
  exact ⟨a,b,c,q,large,high⟩

end Collatz.Hits
