module

public import Triples.Templates
public import Triples.Descent
import Mathlib.Tactic.Linarith

/-!
# Classification of finite-count tails (Appendix A)

After sufficiently many low bits have been removed from z/805 the
numerator belongs to [−805,0]. A bounded number of triples implies
a final tail without triples. The finite check needs just fifty
positions to force one of the twenty-two possible states. Doubling
transports their residues back to the original numerator.
-/

@[expose] public section
namespace Collatz.Triples

/-- Monotonicity in the number of bits for a signed word. -/
theorem score_mono (q z : ℤ) {k l : ℕ} (h : k ≤ l) : score q z k ≤ score q z l := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => rw [score]; omega

/-- A bounded nondecreasing score eventually stops increasing. -/
theorem score_stable {z q : ℤ} {C : ℕ} (bound : ∀ i, score q z i ≤ C) :
    ∃ k, ∀ i ≥ k, tail q z i%8 ≠ (-q)%8 := by
  classical
  let values := (Finset.range (C+1)).filter fun n => ∃ j, score q z j = n
  have mem : ∀ j, score q z j ∈ values := fun j =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := bound j; omega),j,rfl⟩
  have ex : values.Nonempty := ⟨_,mem 0⟩
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp (values.max'_mem ex)).2
  refine ⟨k,?_⟩
  intro i hi hitAt
  have large := score_mono q z (by omega : k ≤ i+2)
  have last : score q z (i+2+1) ≤ values.max' ex := values.le_max' _ (mem (i+2+1))
  rw [score,Nat.add_sub_cancel,ite_eq_left ⟨by omega,hitAt⟩] at last
  omega

/-- Each removed bit reduces the excess above zero or below −q.
A negative numerator remains strictly negative. -/
theorem tail_range {z q : ℤ} (pos : 0 < q) (odd : q%2 = 1) (i : ℕ) :
    -q*2^i+z < 2^i*tail q z i ∧ 2^i*tail q z i ≤ z := by
  induction i with
  | zero => simp [tail,pos]
  | succ i ih =>
    have eq := strip_eq odd (tail q z i)
    rw [tail,pow_succ,mul_assoc _ 2,eq]
    have p : (0 : ℤ) < 2^i := by positivity
    rcases Int.emod_two_eq_zero_or_one (tail q z i) with h | h <;> rw [h] <;>
      constructor <;> linarith [mul_pos pos p]

/-- Once 2^i exceeds the magnitude, the signed state belongs to
the finite interval used by the deletion check. -/
theorem tail_small {z q : ℤ} (pos : 0 < q) (odd : q%2 = 1) {i : ℕ} (size : |z| < 2^i) :
    -q ≤ tail q z i ∧ tail q z i ≤ 0 ∧ (z < 0 → tail q z i < 0) := by
  obtain ⟨lo,hi⟩ := tail_range (z := z) pos odd i
  have hp : (0 : ℤ) < 2^i := by positivity
  obtain ⟨l,h⟩ := abs_lt.mp size
  refine ⟨?_,?_,?_⟩
  · by_contra! e
    have := mul_le_mul_of_nonneg_left (show tail q z i ≤ -q-1 by omega) hp.le
    linarith
  · by_contra! e
    have := mul_le_mul_of_nonneg_left (show 1 ≤ tail q z i by omega) hp.le
    linarith
  · intro neg
    by_contra! e
    linarith [mul_nonneg hp.le e]

/-- A bounded search for a future triple, starting at numerator −a.
Only nonnegative machine-independent natural arithmetic is needed. -/
def clearTail (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, a => a%8 != q%8 && clearTail q k ((a+q*(a%2))/2)

/-- Turn absence of hits throughout the remaining nonpositive tail into the finite
clearance condition. -/
theorem tail_clear {q z : ℤ} (pos : 0 < q) (odd : q%2 = 1) (k i : ℕ)
    (low : tail q z i ≤ 0) (none : ∀ j ≥ i, tail q z j%8 ≠ (-q)%8) :
    clearTail q.toNat k (-tail q z i).toNat = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [clearTail]
    simp only [Bool.and_eq_true,bne_iff_ne]
    have eq := strip_eq odd (tail q z i)
    have h := none i le_rfl
    constructor
    · omega
    · have e : ((-tail q z i).toNat+q.toNat*((-tail q z i).toNat%2))/2 =
          (-tail q z (i+1)).toNat := by
        rw [tail]
        rcases Int.emod_two_eq_zero_or_one (tail q z i) with b | b
        · rw [show (-tail q z i).toNat%2 = 0 by omega,mul_zero]
          rw [b,mul_zero] at eq
          omega
        · rw [show (-tail q z i).toNat%2 = 1 by omega,mul_one]
          rw [b,mul_one] at eq
          omega
      rw [e]
      apply ih (i+1) _ (fun j hj => none j (by omega))
      rw [tail]
      have := mul_nonneg pos.le (Int.emod_nonneg (tail q z i) (by decide : (2 : ℤ) ≠ 0))
      omega

set_option maxHeartbeats 8000000 in
/-- Check the possible phases for every residue through 805, including both boundary
representatives. -/
theorem clear_phases : Sieve.check (fun a =>
    805 < a || !clearTail 805 50 a || phases.contains a) 0 10 = true := by decide +kernel

/-- The extra sign condition excludes negative integers. It is
preserved on going backwards, as a negative numerator stays negative. -/
def Allowed (z : ℤ) := (-z%805).toNat ∈ phases ∧ (z < 0 → -z%805 ≠ 0)

/-- Undo a halving by doubling the residue before pulling the classification back to
the original numerator. -/
private theorem unstrip {z : ℤ} (h : Allowed (strip 805 z)) : Allowed z := by
  have eq := strip_eq (by decide : (805 : ℤ)%2 = 1) z
  have rem : -z%805 = 2*(-strip 805 z%805)%805 := by
    have e : -z ≡ 2*(-strip 805 z) [ZMOD 805] :=
      Int.modEq_iff_dvd.mpr ⟨z%2,by linarith⟩
    exact Eq.trans e (Int.mul_emod _ _ _)
  have check : phases.all (fun a => (phases.contains (2*a%805))) = true := by decide +kernel
  constructor
  · have mem := List.all_eq_true.mp check _ h.1
    have e : (-z%805).toNat = 2*(-strip 805 z%805).toNat%805 := by
      rw [rem]
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    rw [e]
    exact List.contains_iff_mem.mp mem
  · intro neg
    have ne := h.2 (by omega)
    rw [rem]
    have hp := Int.emod_nonneg (-strip 805 z) (by decide : (805 : ℤ) ≠ 0)
    have hu := Int.emod_lt_of_pos (-strip 805 z) (by decide : (0 : ℤ) < 805)
    clear eq rem h neg
    generalize -strip 805 z%805 = w at *
    omega

/-- Bounded counts over all finite widths force a listed residue. -/
theorem allowed_of_bounded {z : ℤ} {C : ℕ} (h : ∀ i, score 805 z i ≤ C) :
    Allowed z := by
  obtain ⟨k,none⟩ := score_stable h
  obtain ⟨r,lt⟩ := pow_unbounded_of_one_lt |z| (by decide : (1 : ℤ) < 2)
  let i := max k r
  have big := lt.trans_le (pow_le_pow_right₀ (by decide) (le_max_right k r))
  obtain ⟨lo,hi,_⟩ := tail_small (by decide : (0 : ℤ) < 805) (by decide) big
  change tail 805 z i ≤ 0 at hi
  have clear := tail_clear (by decide : (0 : ℤ) < 805) (by decide) 50 i hi
    (fun j hj => none j ((le_max_left _ _).trans hj))
  let a := (-tail 805 z i).toNat
  have small : a ≤ 805 := by unfold a i; omega
  have test := Sieve.checked _ _ _ clear_phases a (by omega) (by omega)
  have good : clearTail 805 50 a = true := clear
  have mem : a ∈ phases := by simpa [good,Nat.not_lt.mpr small] using test
  have bound : a < 805 := by
    have check : phases.all (fun n => decide (n < 805)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check _ mem)
  have back : ∀ j, Allowed (tail 805 z j) → Allowed z := by
    intro j
    induction j with
    | zero => exact fun g => g
    | succ j ih => exact fun g => ih (unstrip g)
  apply back i
  have e : -tail 805 z i%805 = -tail 805 z i := Int.emod_eq_of_lt (by omega)
    (by unfold a at bound; omega)
  rw [Allowed,e]
  exact ⟨mem,by omega⟩

end Collatz.Triples
