module

public import Interchange.Reference
public import Interchange.Lap
public import Interchange.Allowance

/-! No affordable visitor reaches the site just before the run of
921 ones. An apparent exception at exactly half the dyadic period
would have to be both an odd successor and 1 modulo 3. -/
@[expose] public section
namespace Collatz.Interchange.Example

set_option exponentiation.threshold 2048

theorem unit {n : ℕ} (a : realizes n front) :
    ∃ u, 0 < u ∧ height n 4+34 = 2^990*u ∧ height n 994+34 = 3^630*u := by
  obtain ⟨_,e,u,hu⟩ := frame a
  refine ⟨u,?_,hu,?_⟩
  · apply Nat.pos_of_mul_pos_left (a := 2^990)
    rw [← hu]
    exact Nat.succ_pos _
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^990 by positivity)
    rw [e,hu,mul_left_comm]

private theorem at_least {a y u l : ℕ} (e : y+a = 2^l*(3^(630-odds y l)*u))
    (hit : mag^[l] a = 34) : 17 ≤ a := by
  have pos := (score_path e hit).1
  by_contra! h
  have test : (List.range 17).all (fun i => score i == 0) = true := by decide +kernel
  have zero := List.all_eq_true.mp test a (List.mem_range.mpr h)
  simp at zero
  omega

private theorem scale {L X y a u : ℕ} (hu : X+34 = 2^990*u) (e : y+a = L*u)
    (bound : 2^990*a ≤ 35*L) : L*(X-1) ≤ 2^990*y := by
  have eq : 2^990*(y+a) = L*(X+34) := by rw [hu,e,mul_left_comm]
  rw [mul_add,mul_add,mul_comm L 34] at eq
  have lt : 0 < X := by
    by_contra! h
    by_cases v : u = 0
    · rw [v,mul_zero] at hu; omega
    · have lo : 2^990 ≤ 2^990*u := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hL : L*(X-1)+L = L*X := by rw [← Nat.mul_succ, show (X-1).succ = X by omega]
  omega

/-- The two alternatives after trimming have different obstructions.
A genuine origin must be smaller than n. A retained point must be an
odd successor, and the allowance of four ticks controls its size. -/
private theorem impossible {n x i r u X a : ℕ}
    (sm : x < n) (hx : 16*(X+1) = 81*(n+1)) (hu : X+34 = 2^990*u)
    (hi : odds x i ≤ 4) (p : odds (height x i) r ≤ 630)
    (after : i = 0 ∨ (odds (height x i) r = 630 ∧ height x i % 3 = 2))
    (e : height x i+a = 2^r*(3^(630-odds (height x i) r)*u))
    (hit : mag^[r] a = 34) : False := by
  obtain ⟨le,bound⟩ := half e p hit
  have amin := at_least e hit
  rw [← mul_assoc] at e
  have hs := scale hu e bound
  rcases after with h|⟨h,odd⟩
  · subst i
    change 2^r*3^(630-odds x r)*(X-1) ≤ 2^990*x at hs
    have low := Nat.mul_le_mul_right (X-1) le
    change 2^990*(X-1) ≤ 2*(2^r*3^(630-odds x r))*(X-1) at low
    rw [mul_assoc 2] at low
    have cmp : X-1 ≤ 2*x := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2^990 by positivity)
      rw [mul_left_comm]
      exact low.trans (Nat.mul_le_mul_left 2 hs)
    clear * - hx cmp sm
    omega
  · have size := allowance hi
    rw [h,Nat.sub_self,pow_zero,mul_one] at le bound e hs
    by_cases big : 990 ≤ r
    · have low := Nat.mul_le_mul_right (X-1) (Nat.pow_le_pow_right (by decide : 0 < 2) big)
      have cmp := Nat.le_of_mul_le_mul_left (low.trans hs) (by positivity)
      clear * - hx sm size cmp
      omega
    · have rr : r = 989 := by
        rw [← pow_succ'] at le
        have : 990 ≤ r+1 := Nat.le_of_not_gt (fun z =>
          (Nat.pow_lt_pow_right (by decide : 1 < 2) z).not_ge le)
        clear * - big this
        omega
      clear hit h p hi hs le
      rw [rr] at bound e
      have ha : 2*a ≤ 35 := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^989 by positivity)
        rw [← mul_assoc,← pow_succ,mul_comm (2^989) 35]
        exact bound
      have eq : X+34 = 2*(height x i+a) := by
        rw [hu,e,← mul_assoc,← pow_succ']
      clear * - hx amin ha odd eq
      omega

theorem no_front {n x s : ℕ} (a : realizes n front) (hx : 0 < x)
    (smallX : x < n) (meet : height x s = height n 994) (cost : odds x s ≤ 634) : False := by
  obtain ⟨i,r,hs,hi,p,after⟩ := trim (h := 4) (m := 630) cost
  obtain ⟨u,_,hu,hf⟩ := unit a
  rw [hs,height_add] at meet
  rw [← meet] at hf
  obtain ⟨b,_,e,hit⟩ := reference (height_pos hx i) (by decide : 0 < 34) p hf
  exact impossible smallX (frame a).1 hu hi p after e hit

end Collatz.Interchange.Example
