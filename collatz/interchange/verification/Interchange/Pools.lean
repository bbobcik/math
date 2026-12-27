module

public import Interchange.Signed

/-! Closed sets for the negative shortcut map. The tests below check
each successor, including those outside the initial interval. Thus
membership controls paths of every duration. -/
@[expose] public section
namespace Collatz.Interchange.Example

def small := List.range 37 ++ [37,40,43,46,49,52,55,64,73,82,109,41,163,61,244,91,122,136,68]
def large := List.range 101 ++
  [103,106,109,112,115,118,121,124,127,130,133,136,139,142,145,148,154,163,
   172,181,190,199,208,217,244,271,298,104,325,122,406,149,487,203,223,730,
   304,334,365,152,167,547,250,820,125,410,187,205,280,307,140,460,230]

/-- At shifts one through three the target magnitude is between
100 and 101 or already above 244. At larger shifts it exceeds 820. -/
theorem closed :
    small.all (fun a => small.contains (mag a) &&
      (a < 100 || (101 < a && a ≤ 244))) = true ∧
    large.all (fun a => large.contains (mag a) && a ≤ 820) = true := by decide +kernel

/-- At a magnitude of at least D the odd rule multiplies the magnitude
by at least mag D / D, for odd D. The two applications use D = 37
and D = 101. Raise to the power K to clear fractional exponents. -/
theorem step {a D K E : ℕ} (h : D ≤ a) (pos : 0 < D) (odd : D%2 = 1)
    (gain : 2^E*D^K ≤ (2*mag D)^K) :
    (if a%2 = 1 then 2^E else 1)*a^K ≤ 2^K*(mag a)^K := by
  rw [← mul_pow]
  by_cases ha : a%2 = 1
  · rw [ite_eq_left ha]
    have eq1 : 2*mag D+1 = 3*D := by unfold mag; rw [ite_eq_right (by omega)]; omega
    have eq2 : 2*mag a+1 = 3*a := by unfold mag; rw [ite_eq_right (by omega)]; omega
    have mul : 2*mag D*a ≤ D*(2*mag a) := by
      nlinarith only [h,congrArg (fun z => z*a) eq1,congrArg (fun z => D*z) eq2]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < D^K by positivity)
    rw [← mul_assoc, mul_comm (D^K),← mul_pow D]
    have e := Nat.mul_le_mul_right (a^K) gain
    rw [← mul_pow] at e
    exact e.trans (Nat.pow_le_pow_left mul K)
  · rw [ite_eq_right ha,one_mul,show 2*mag a = a by unfold mag; rw [ite_eq_left (by omega)]; omega]

/-- The factor 2^E is charged at odd ticks, while 2^K occurs at
every tick. Taking products along the path leaves both clocks visible. -/
theorem outside {a x b l D K E : ℕ} {S : List ℕ}
    (init : ∀ i < D, i ∈ S) (stable : ∀ i ∈ S, mag i ∈ S)
    (pos : 0 < D) (odd : D%2 = 1) (gain : 2^E*D^K ≤ (2*mag D)^K)
    (e : x+a = 2^l*b) (miss : mag^[l] a ∉ S) :
    D ≤ a ∧ (2^E)^odds x l*a^K ≤ (2^K)^l*(mag^[l] a)^K := by
  induction l generalizing x a b with
  | zero =>
    exact ⟨le_of_not_gt (fun h => miss (init a h)),by simp [odds,InverseTree.forwardBits]⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply] at miss ⊢
    rw [pow_succ,mul_right_comm] at e
    have same : x%2 = a%2 := by omega
    have next : tick x + mag a = 2^l*((if a%2=1 then 3 else 1)*b) := by
      rw [mul_left_comm]
      unfold tick mag
      split_ifs <;> omega
    have notin : a ∉ S := by
      intro h
      apply miss
      have all (r y : ℕ) (hy : y ∈ S) : mag^[r] y ∈ S := by
        induction r with
        | zero => exact hy
        | succ r hr => rw [Function.iterate_succ_apply']; exact stable _ hr
      exact all l _ (stable _ h)
    have big := le_of_not_gt (fun h => notin (init a h))
    have mult : (2^E)^odds x (l+1) =
        (2^E)^odds (tick x) l * (if a%2 = 1 then 2^E else 1) := by
      by_cases ha : a%2=1 <;> simp [odds,InverseTree.forwardBits_succ,same,ha,pow_succ]
    have g := (ih next miss).2
    refine ⟨big,?_⟩
    rw [mult,mul_assoc,pow_succ']
    apply (Nat.mul_le_mul_left _ (step big pos odd gain)).trans
    rw [mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul_left _ g

end Collatz.Interchange.Example
