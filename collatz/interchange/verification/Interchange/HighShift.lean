module

public import Interchange.NoFront

/-! A visitor to a scaled copy of the reference value would have to
reach a negative magnitude outside a small closed set. Its growth there
is too rapid. The exponent 79/50 is used for the larger shifts only. -/
@[expose] public section
namespace Collatz.Interchange.Example

set_option exponentiation.threshold 2048

private theorem numeric {b k : ℕ} (h : b ≤ 34*3^k) (hk : k ≤ 400) :
    (2^990)^50*b^50 < (2^79)^(630+k)*36^50 := by
  have cmp : (3^k)^50 * ((2:ℕ)^990)^50 < (2^79)^(630+k) := by
    have sq : ((3^k)^50 * ((2:ℕ)^990)^50)^2 < ((2^79)^(630+k))^2 := by
      rw [mul_pow,← pow_mul (3^k),← pow_mul 3, Nat.mul_comm k,pow_mul 3]
      have g := Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^100 ≤ 2^159) k
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ g)
      rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_not_ge (fun e => sq.not_ge (Nat.pow_le_pow_left e _))
  calc
    _ ≤ (2^990)^50*(36*3^k)^50 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (h.trans (Nat.mul_le_mul_right _ (by decide : 34 ≤ 36))) _)
    _ = (3^k)^50*(2^990)^50*36^50 := by
      rw [mul_pow,← mul_assoc,mul_comm _ ((3^k)^50),← mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_right cmp (by positivity)

private theorem small_numeric {b k : ℕ} (h : b ≤ 34*3^k) (hk : k ≤ 3) :
    (2^990)^7*b^7 < (2^11)^(630+k)*36^7 := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 7))
  interval_cases k <;> decide +kernel

/-- At every retained start y below X the input displacement L
cannot exceed a/36 periods when a ≥ 37. -/
private theorem short_scale {X y a L u : ℕ} (big : 74 ≤ X) (low : y < X)
    (hu : X+34 = 2^990*u) (e : y+a = L*u) (ha : 37 ≤ a) :
    L*36 ≤ 2^990*a := by
  have cmp : 36*(y+a) ≤ a*(X+34) := by
    nlinarith only [low,big,ha,
      Nat.mul_le_mul_left (a-37) big, Nat.sub_add_cancel ha,
      congrArg (fun z : ℕ => z*X) (Nat.sub_add_cancel ha)]
  rw [e,hu] at cmp
  have pos : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega,mul_zero] at hu
    omega
  apply Nat.le_of_mul_le_mul_right _ pos
  rwa [mul_right_comm L, mul_comm (L*u),mul_right_comm (2^990),mul_comm (2^990*u)]

/-- The same cancellation works in both ranges. -/
private theorem contradiction_of_growth {a b k y r u X K E : ℕ}
    (big : 74 ≤ X) (low : y < X) (hu : X+34 = 2^990*u)
    (p : odds y r ≤ 630+k)
    (e : y+a = 2^r*(3^(630+k-odds y r)*u)) (ha : 37 ≤ a)
    (h : 2^E ≤ (3:ℕ)^K)
    (g : (2^E)^odds y r*a^K ≤ (2^K)^r*b^K)
    (comp : (2^990)^K*b^K < (2^E)^(630+k)*36^K) : False := by
  let L := 2^r*3^(630+k-odds y r)
  have f := inflate p h g
  rw [← mul_assoc] at e
  have z := Nat.pow_le_pow_left (short_scale big low hu e ha) K
  rw [mul_pow _ 36,mul_pow _ a] at z
  have lt := Nat.mul_lt_mul_of_pos_right comp (show 0 < a^K by positivity)
  apply lt.not_ge
  calc
    _ = (2^E)^(630+k)*a^K*36^K := by ac_rfl
    _ ≤ L^K*b^K*36^K := Nat.mul_le_mul_right _ f
    _ = L^K*36^K*b^K := by ac_rfl
    _ ≤ (2^990)^K*a^K*b^K := Nat.mul_le_mul_right _ z
    _ = _ := by ac_rfl

theorem no_scaled {n x s k b : ℕ} (a : realizes n front) (hx : 0 < x)
    (sm : x < n) (hk : 0 < k) (top : k ≤ 400)
    (lo : 1+33*3^k ≤ b) (hi : b ≤ 33*3^k+2^k)
    (meet : height x s+b = 3^k*(height n 994+34)) (cost : odds x s ≤ 634+k) :
    False := by
  obtain ⟨i,r,hs,hh,p,_⟩ := trim (h := 4) (m := 630+k) (by rw [← add_assoc]; exact cost)
  obtain ⟨u,hpos,hu,hf⟩ := unit a
  rw [hs,height_add,hf,← mul_assoc,← pow_add,add_comm k] at meet
  obtain ⟨c,_,e,hit⟩ := reference (height_pos hx i) (show 0 < b by omega) p meet
  have big : 74 ≤ height n 4 := by
    have le := Nat.le_mul_of_pos_right (2^990) hpos
    rw [← hu] at le
    exact (by have := (show 108 ≤ (2:ℕ)^990 by decide +kernel).trans le; clear * - this; omega)
  have low : height x i < height n 4 := by
    have hn := (frame a).1
    have h := allowance hh
    clear * - h hn sm
    omega
  have total : b ≤ 34*3^k := by
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
    omega
  by_cases short : k ≤ 3
  · have miss : mag^[r] c ∉ small := by
      rw [hit]
      intro h
      have t := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp closed.1 _ h)).2
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
      clear * - t hk short lo hi
      interval_cases k <;> omega
    obtain ⟨hc,g⟩ := outside (D := 37) (K := 7) (E := 11)
      (fun _ z => List.mem_append_left _ (List.mem_range.mpr z))
      (fun _ z => List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp closed.1 _ z)).1)
      (by decide) (by decide) (by decide) e miss
    rw [hit] at g
    exact contradiction_of_growth big low hu p e hc (by decide) g (small_numeric total short)
  · have miss : mag^[r] c ∉ large := by
      rw [hit]
      intro h
      have t := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp closed.2 _ h)).2
      simp only [decide_eq_true_eq] at t
      have le := Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ k by omega)
      clear * - t lo le
      omega
    obtain ⟨hc,g⟩ := outside (D := 101) (K := 50) (E := 79)
      (fun _ z => List.mem_append_left _ (List.mem_range.mpr z))
      (fun _ z => List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp closed.2 _ z)).1)
      (by decide) (by decide) (by decide +kernel) e miss
    rw [hit] at g
    exact contradiction_of_growth big low hu p e ((by decide : 37 ≤ 101).trans hc)
      (by decide +kernel) g (numeric total top)

end Collatz.Interchange.Example
