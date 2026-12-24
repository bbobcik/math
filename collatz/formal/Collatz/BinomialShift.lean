module

public import Collatz.BinomialQuarter
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite shifts of the quarter-binomial law. These estimates compare
marked-tick counts after removing a bounded number of independent ticks. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset Real

/-- The binomial law translated right by i, extended by zero to the left. -/
def shiftedBin (k i m : ℕ) := if i ≤ m then binomialQuarter k (m-i) else 0

/-- A translated binomial mass remains nonnegative. -/
theorem shiftedBin_nonneg (k i m : ℕ) : 0 ≤ shiftedBin k i m := by
  unfold shiftedBin
  split <;> simp [binomial_nonneg]

/-- Taking one Bernoulli tick splits any weighted sum into its two shifts. -/
private theorem weighted_step (g : ℕ → ℝ) (k : ℕ) :
    (∑ m ∈ range (k+2), g m * binomialQuarter (k+1) m) =
      (3/4:ℝ)*(∑ m ∈ range (k+1), g m * binomialQuarter k m) +
      (1/4:ℝ)*(∑ m ∈ range (k+1), g (m+1) * binomialQuarter k m) := by
  simp_rw [binomial_step,mul_add,sum_add_distrib]
  have even : (∑ m ∈ range (k+2), g m * ((3/4:ℝ)*binomialQuarter k m)) =
      (3/4:ℝ)*∑ m ∈ range (k+1), g m * binomialQuarter k m := by
    rw [sum_range_succ, binomial_zero (show k < k+1 by omega)]
    simp [mul_sum,mul_comm,mul_left_comm]
  rw [even]
  have odd : (∑ m ∈ range (k+2), g m * (if m=0 then 0 else (1/4:ℝ)*binomialQuarter k (m-1))) =
      (1/4:ℝ)*∑ m ∈ range (k+1), g (m+1) * binomialQuarter k m := by
    rw [sum_range_succ']
    simp [mul_sum,mul_left_comm]
  rw [odd]

/-- The expected number of marked ticks is one quarter of the clock. -/
private theorem first_moment (k : ℕ) :
    ∑ m ∈ range (k+1), (m:ℝ)*binomialQuarter k m = (k:ℝ)/4 := by
  induction k with
  | zero => simp [binomialQuarter]
  | succ k ih =>
    have step := weighted_step (fun m => (m:ℝ)) k
    have tail : (∑ m ∈ range (k+1), ((m:ℝ)+1)*binomialQuarter k m) = (k:ℝ)/4+1 := by
      simp_rw [add_mul,one_mul,sum_add_distrib]
      rw [ih,binomial_sum le_rfl]
    push_cast at step
    rw [ih] at step
    rw [tail] at step
    push_cast
    linarith

/-- The second raw moment gives variance 3k/16. -/
private theorem second_moment (k : ℕ) :
    ∑ m ∈ range (k+1), (m:ℝ)^2*binomialQuarter k m =
      (k:ℝ)^2/16 + 3*(k:ℝ)/16 := by
  induction k with
  | zero => simp [binomialQuarter]
  | succ k ih =>
    have step := weighted_step (fun m => (m:ℝ)^2) k
    have tail : (∑ m ∈ range (k+1), ((m:ℝ)+1)^2*binomialQuarter k m) =
        ((k:ℝ)^2/16+3*(k:ℝ)/16) + 2*((k:ℝ)/4) + 1 := by
      have eq : (∑ m ∈ range (k+1), ((m:ℝ)+1)^2*binomialQuarter k m) =
          (∑ m ∈ range (k+1), (m:ℝ)^2*binomialQuarter k m) +
          2*(∑ m ∈ range (k+1), (m:ℝ)*binomialQuarter k m) +
          ∑ m ∈ range (k+1), binomialQuarter k m := by
        rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro m _
        ring
      rw [eq,ih,first_moment,binomial_sum le_rfl]
    simp only [Nat.cast_add,Nat.cast_one] at step
    rw [ih,tail] at step
    push_cast
    nlinarith

/-- The centered second moment is the binomial variance 3k/16. -/
theorem binomial_variance (k : ℕ) :
    ∑ m ∈ range (k+1), ((m:ℝ)-(k:ℝ)/4)^2 * binomialQuarter k m = 3*(k:ℝ)/16 := by
  have eq : (∑ m ∈ range (k+1), ((m:ℝ)-(k:ℝ)/4)^2 * binomialQuarter k m) =
      (∑ m ∈ range (k+1), (m:ℝ)^2*binomialQuarter k m) -
      (k:ℝ)/2*(∑ m ∈ range (k+1), (m:ℝ)*binomialQuarter k m) +
      ((k:ℝ)^2/16)*(∑ m ∈ range (k+1), binomialQuarter k m) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    ring
  rw [eq,second_moment,first_moment,binomial_sum le_rfl]
  ring

/-- Marking one of the m successes removes one success from the remaining
n ticks. This is the binomial coefficient identity used for smoothing. -/
private theorem marked_identity (n m : ℕ) :
    (m:ℝ)*binomialQuarter (n+1) m = ((n:ℝ)+1)/4 * shiftedBin n 1 m := by
  cases m with
  | zero => simp [shiftedBin]
  | succ m =>
    by_cases hm : m ≤ n
    · have choose_nat := Nat.add_one_mul_choose_eq n m
      have choose_real : ((n:ℝ)+1)*(n.choose m:ℝ) =
          ((n+1).choose (m+1):ℝ)*((m:ℝ)+1) := by exact_mod_cast choose_nat
      simp only [shiftedBin,show 1 ≤ m+1 by omega,ite_true,Nat.add_sub_cancel,
        binomialQuarter,Nat.add_sub_add_right,pow_succ,Nat.cast_add,Nat.cast_one]
      have e := congrArg (fun x : ℝ => x * ((1/4:ℝ)^m) * ((3/4:ℝ)^(n-m))) choose_real
      nlinarith
    · have a : n < m := by omega
      have b : n+1 < m+1 := by omega
      simp [shiftedBin,binomial_zero a,binomial_zero b]

/-- Adjacent masses differ by the centered count times the next law. -/
private theorem adjacent_identity (n m : ℕ) :
    binomialQuarter n m - shiftedBin n 1 m =
      (4/3:ℝ)*(1-4*(m:ℝ)/((n:ℝ)+1))*binomialQuarter (n+1) m := by
  have step : binomialQuarter (n+1) m =
      (3/4:ℝ)*binomialQuarter n m + (1/4:ℝ)*shiftedBin n 1 m := by
    have h := binomial_step n m
    cases m <;> simpa [shiftedBin] using h
  have mark := marked_identity n m
  have den : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  nlinarith

/-- Extending the variance sum past the support adds only zero terms. -/
private theorem variance_extended {k N : ℕ} (h : k ≤ N) :
    ∑ m ∈ range (N+1), ((m:ℝ)-(k:ℝ)/4)^2 * binomialQuarter k m = 3*(k:ℝ)/16 := by
  rw [← binomial_variance k]
  symm
  apply sum_subset (range_mono (by omega))
  intro x hx hn
  simp [binomial_zero (show k < x by simp only [mem_range] at hx hn; omega)]

/-- The expected absolute deviation is at most the square root of the clock. -/
private theorem abs_deviation {k N : ℕ} (h : k ≤ N) :
    ∑ m ∈ range (N+1), |(m:ℝ)-(k:ℝ)/4| * binomialQuarter k m ≤ Real.sqrt k := by
  let S := range (N+1)
  let a (m : ℕ) := |(m:ℝ)-(k:ℝ)/4| * Real.sqrt (binomialQuarter k m)
  let b (m : ℕ) := Real.sqrt (binomialQuarter k m)
  have cs := sum_mul_sq_le_sq_mul_sq S a b
  have left : (∑ m ∈ S, a m*b m) =
      ∑ m ∈ range (N+1), |(m:ℝ)-(k:ℝ)/4| * binomialQuarter k m := by
    apply sum_congr rfl
    intro m _
    dsimp [a,b]
    rw [mul_assoc,Real.mul_self_sqrt (binomial_nonneg k m)]
  have righta : (∑ m ∈ S, a m^2) = 3*(k:ℝ)/16 := by
    have e : (∑ m ∈ S, a m^2) =
        ∑ m ∈ range (N+1), ((m:ℝ)-(k:ℝ)/4)^2 * binomialQuarter k m := by
      apply sum_congr rfl
      intro m _
      dsimp [a]
      rw [mul_pow, sq_abs, Real.sq_sqrt (binomial_nonneg k m)]
    rw [e,variance_extended h]
  have rightb : (∑ m ∈ S, b m^2) = 1 := by
    dsimp [b,S]
    simp_rw [Real.sq_sqrt (binomial_nonneg _ _)]
    exact binomial_sum h
  rw [left,righta,rightb,mul_one] at cs
  have nonneg : 0 ≤ ∑ m ∈ range (N+1), |(m:ℝ)-(k:ℝ)/4| * binomialQuarter k m :=
    sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (binomial_nonneg _ _)
  have rootsq : (Real.sqrt k)^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  nlinarith [Real.sqrt_nonneg (k:ℝ)]

/-- A one-place translation has total distance at most six divided by
the square root of the augmented clock. -/
theorem binomial_adjacent {n N : ℕ} (h : n+1 ≤ N) :
    ∑ m ∈ range (N+1), |binomialQuarter n m - shiftedBin n 1 m| ≤
      6 / Real.sqrt ((n:ℝ)+1) := by
  let K : ℝ := (n:ℝ)+1
  have kp : 0 < K := by dsimp [K]; positivity
  have point (m : ℕ) : |binomialQuarter n m - shiftedBin n 1 m| =
      ((16/3:ℝ)/K) * (|(m:ℝ)-K/4| * binomialQuarter (n+1) m) := by
    rw [adjacent_identity]
    have e : 1-4*(m:ℝ)/K = (-4/K)*((m:ℝ)-K/4) := by field_simp; ring
    change |(4/3:ℝ)*(1-4*(m:ℝ)/K)*binomialQuarter (n+1) m| = _
    rw [e,abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4/3),
      abs_of_nonneg (binomial_nonneg _ _),abs_mul,abs_div,abs_neg,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_of_pos kp]
    ring
  have bound : (∑ m ∈ range (N+1), |binomialQuarter n m - shiftedBin n 1 m|) ≤
      ((16/3:ℝ)/K) * Real.sqrt K := by
    simp_rw [point]
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [K] using (abs_deviation (k := n+1) h)
  have rp : 0 < Real.sqrt K := Real.sqrt_pos.2 kp
  have sq : (Real.sqrt K)^2 = K := Real.sq_sqrt kp.le
  apply bound.trans
  apply (le_div_iff₀ rp).2
  field_simp
  nlinarith

/-- Translating both arguments preserves the translated binomial mass. -/
private theorem shifted_add (n i j m : ℕ) :
    shiftedBin n (i+j) (i+m) = shiftedBin n j m := by
  unfold shiftedBin
  by_cases h : j ≤ m <;> simp [h,show (i+j ≤ i+m) ↔ j ≤ m by omega,
    show i+m-(i+j) = m-j by omega]

/-- A common translation can only remove terms from a finite distance sum. -/
private theorem distance_translate (n i a b N : ℕ) :
    (∑ m ∈ range (N+1), |shiftedBin n (i+a) m-shiftedBin n (i+b) m|) ≤
      ∑ m ∈ range (N+1), |shiftedBin n a m-shiftedBin n b m| := by
  by_cases hi : i ≤ N+1
  · have decomp : N+1 = i+(N+1-i) := by omega
    conv_lhs => rw [decomp,sum_range_add]
    have first : (∑ m ∈ range i, |shiftedBin n (i+a) m-shiftedBin n (i+b) m|) = 0 := by
      apply sum_eq_zero
      intro m hm
      have hm' := mem_range.mp hm
      simp [shiftedBin,show ¬i+a ≤ m by omega,show ¬i+b ≤ m by omega]
    rw [first,zero_add]
    simp_rw [shifted_add]
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro _ _ _
    exact abs_nonneg _
  · have z : (∑ m ∈ range (N+1), |shiftedBin n (i+a) m-shiftedBin n (i+b) m|) = 0 := by
      apply sum_eq_zero
      intro m hm
      have hm' := mem_range.mp hm
      simp [shiftedBin,show ¬i+a ≤ m by omega,show ¬i+b ≤ m by omega]
    rw [z]
    exact sum_nonneg fun _ _ => abs_nonneg _

/-- Finite total distance between two shifts of the same binomial law. -/
private def distance (n a b N : ℕ) :=
  ∑ m ∈ range (N+1), |shiftedBin n a m-shiftedBin n b m|

/-- The triangle inequality holds before taking any limit. -/
private theorem distance_triangle (n a b c N : ℕ) :
    distance n a c N ≤ distance n a b N + distance n b c N := by
  unfold distance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro m _
  exact abs_sub_le _ _ _

/-- Changing the translation by one costs at most the unshifted adjacent bound. -/
private theorem distance_one {n N : ℕ} (h : n+1 ≤ N) (t : ℕ) :
    distance n t (t+1) N ≤ 6/Real.sqrt ((n:ℝ)+1) := by
  have tr := distance_translate n t 0 1 N
  have b := binomial_adjacent (n := n) h
  have e : distance n t (t+1) N ≤
      ∑ m ∈ range (N+1), |binomialQuarter n m-shiftedBin n 1 m| := by
    simpa [distance,shiftedBin] using tr
  exact e.trans b

/-- Repeated one-step changes cost at most their number times the one-step bound. -/
private theorem distance_steps {n N : ℕ} (h : n+1 ≤ N) (a r : ℕ) :
    distance n a (a+r) N ≤ (r:ℝ)*(6/Real.sqrt ((n:ℝ)+1)) := by
  induction r with
  | zero => simp [distance]
  | succ r ih =>
    have tri := distance_triangle n a (a+r) (a+r+1) N
    have one := distance_one h (a+r)
    have e : a+(r+1) = a+r+1 := by omega
    rw [e]
    push_cast
    nlinarith

/-- The distance between two shifts is proportional to their separation. -/
private theorem distance_bound {n N : ℕ} (h : n+1 ≤ N) (a b : ℕ) :
    distance n a b N ≤ |(a:ℝ)-(b:ℝ)| * (6/Real.sqrt ((n:ℝ)+1)) := by
  have symmetry : distance n a b N = distance n b a N := by
    simp [distance,abs_sub_comm]
  rcases le_total a b with hab|hba
  · have hs := distance_steps h a (b-a)
    rw [Nat.add_sub_of_le hab] at hs
    have hr : (a:ℝ) ≤ b := by exact_mod_cast hab
    rw [abs_of_nonpos (sub_nonpos.mpr hr)]
    rw [Nat.cast_sub hab] at hs
    simpa [neg_sub] using hs
  · have hr : (b:ℝ) ≤ a := by exact_mod_cast hba
    rw [symmetry,abs_sub_comm,abs_of_nonpos (sub_nonpos.mpr hr)]
    have hs := distance_steps h b (a-b)
    rw [Nat.add_sub_of_le hba] at hs
    rw [Nat.cast_sub hba] at hs
    simpa [neg_sub] using hs

/-- A fixed earlier clock mixed over an independent later binomial count
is exactly the binomial law at the combined clock. -/
theorem binomial_convolution (n s m : ℕ) :
    ∑ a ∈ range (s+1), binomialQuarter s a * shiftedBin n a m =
      binomialQuarter (n+s) m := by
  induction s generalizing m with
  | zero => simp [binomialQuarter,shiftedBin]
  | succ s ih =>
    have step := weighted_step (fun a => shiftedBin n a m) s
    simp only [mul_comm (shiftedBin _ _ _) (binomialQuarter _ _)] at step
    have tail : (∑ a ∈ range (s+1), binomialQuarter s a * shiftedBin n (a+1) m) =
        (if m=0 then 0 else binomialQuarter (n+s) (m-1)) := by
      cases m with
      | zero => simp [shiftedBin]
      | succ m =>
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        have e : ∀ a, shiftedBin n (a+1) (m+1) = shiftedBin n a m := by
          intro a
          simp [shiftedBin]
        simp_rw [e]
        exact ih m
    rw [ih m,tail] at step
    have b := binomial_step (n+s) m
    simp only [Nat.add_assoc] at b ⊢
    cases m <;> simp_all

/-- Mixing over a nonnegative probability law cannot increase total
distance beyond the mixture of the component distances. -/
private theorem mixture_distance (n s i N : ℕ) :
    (∑ m ∈ range (N+1), |shiftedBin n i m-binomialQuarter (n+s) m|) ≤
      ∑ a ∈ range (s+1), binomialQuarter s a * distance n i a N := by
  have point (m : ℕ) : |shiftedBin n i m-binomialQuarter (n+s) m| ≤
      ∑ a ∈ range (s+1), binomialQuarter s a * |shiftedBin n i m-shiftedBin n a m| := by
    have e : shiftedBin n i m-binomialQuarter (n+s) m =
        ∑ a ∈ range (s+1), binomialQuarter s a * (shiftedBin n i m-shiftedBin n a m) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,binomial_sum le_rfl,one_mul,binomial_convolution]
    rw [e]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro a _
    rw [abs_mul,abs_of_nonneg (binomial_nonneg _ _)]
  apply le_trans (sum_le_sum fun m _ => point m)
  simp only [distance,mul_sum]
  rw [sum_comm]

/-- The expected absolute shift is controlled by its bias and standard
deviation. The second term uses the variance bound proved above. -/
private theorem mean_shift_bound (s i : ℕ) :
    (∑ a ∈ range (s+1), binomialQuarter s a * |(i:ℝ)-(a:ℝ)|) ≤
      |(i:ℝ)-(s:ℝ)/4| + Real.sqrt s := by
  have first : (∑ a ∈ range (s+1), binomialQuarter s a * |(i:ℝ)-(s:ℝ)/4|) =
      |(i:ℝ)-(s:ℝ)/4| := by
    rw [← sum_mul,binomial_sum le_rfl,one_mul]
  have second : (∑ a ∈ range (s+1), binomialQuarter s a * |(s:ℝ)/4-(a:ℝ)|) ≤
      Real.sqrt s := by
    simpa [abs_sub_comm,mul_comm] using (abs_deviation (k := s) le_rfl)
  have tri : (∑ a ∈ range (s+1), binomialQuarter s a * |(i:ℝ)-(a:ℝ)|) ≤
      (∑ a ∈ range (s+1), binomialQuarter s a * |(i:ℝ)-(s:ℝ)/4|) +
      (∑ a ∈ range (s+1), binomialQuarter s a * |(s:ℝ)/4-(a:ℝ)|) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro a _
    simpa [mul_add] using mul_le_mul_of_nonneg_left
      (abs_sub_le (i:ℝ) ((s:ℝ)/4) (a:ℝ)) (binomial_nonneg s a)
  rw [first] at tri
  linarith

/-- Removing s ticks and prescribing i marked ticks changes the quarter
binomial law by at most a constant times bias plus standard deviation,
normalized by the square root of the total clock. -/
theorem shift_distance {k s i N : ℕ} (hs : 2*s ≤ k) (hk : 0 < k)
    (hi : i ≤ s) (hN : k ≤ N) :
    ∑ m ∈ range (N+1), |shiftedBin (k-s) i m-binomialQuarter k m| ≤
      20 * (|(i:ℝ)-(s:ℝ)/4| + Real.sqrt s) / Real.sqrt k := by
  by_cases sz : s=0
  · have iz : i=0 := by omega
    subst s
    subst i
    simp [shiftedBin]
  let n := k-s
  have ns : n+s=k := by dsimp [n]; omega
  have hnn : n+1 ≤ N := by dsimp [n]; omega
  let E : ℝ := |(i:ℝ)-(s:ℝ)/4| + Real.sqrt s
  let D : ℝ := 6 / Real.sqrt ((n:ℝ)+1)
  have en : 0 ≤ E := by dsimp [E]; positivity
  have dn : 0 ≤ D := by dsimp [D]; positivity
  have mixed : (∑ m ∈ range (N+1), |shiftedBin n i m-binomialQuarter k m|) ≤ D*E := by
    have hmix := mixture_distance n s i N
    rw [ns] at hmix
    apply hmix.trans
    calc
      _ ≤ ∑ a ∈ range (s+1), binomialQuarter s a * (|(i:ℝ)-(a:ℝ)| * D) := by
        apply sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (distance_bound hnn i a) (binomial_nonneg s a)
      _ = D*(∑ a ∈ range (s+1), binomialQuarter s a * |(i:ℝ)-(a:ℝ)|) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        ring
      _ ≤ D*E := mul_le_mul_of_nonneg_left (mean_shift_bound s i) dn
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have rp : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.2 kp
  have np : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have sqk := Real.sq_sqrt kp.le
  have sqn : (Real.sqrt ((n:ℝ)+1))^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have twice : Real.sqrt (k:ℝ) ≤ 2*Real.sqrt ((n:ℝ)+1) := by
    have hkbound : (k:ℝ) ≤ 2*(n:ℝ) := by dsimp [n]; exact_mod_cast (show k ≤ 2*(k-s) by omega)
    nlinarith
  have ratio : D ≤ 20/Real.sqrt (k:ℝ) := by
    dsimp [D]
    apply (div_le_div_iff₀ np rp).2
    nlinarith
  calc
    _ ≤ D*E := by simpa [n] using mixed
    _ ≤ (20/Real.sqrt (k:ℝ))*E := mul_le_mul_of_nonneg_right ratio en
    _ = _ := by dsimp [E]; ring

end Collatz.InverseTree
