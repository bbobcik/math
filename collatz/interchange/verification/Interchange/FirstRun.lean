module

public import Interchange.Allowance

/-! If the opening matched anywhere, it would match at the end of
the initial string of odd inputs with a strictly positive excess. -/
@[expose] public section
namespace Collatz.Interchange

theorem ones_add (i r : ℕ) : ones (i+r) = ones i ++ ones r := List.replicate_add ..

/-- A scaled equality of heights plus one persists through any run
of odd inputs. Coprimality forces all the same parities. -/
theorem along_ones {x y r b : ℕ} (a : realizes x (ones r)) (hy : 0 < y)
    (e : x+1 = 3^b*(y+1)) :
    odds y r = r ∧ height x r+1 = 3^b*(height y r+1) := by
  have div := run_dvd a
  rw [e] at div
  obtain ⟨u,hu⟩ := ((show Nat.Coprime 2 3 by decide).pow r b).dvd_of_dvd_mul_left div
  have pos := Nat.pos_of_mul_pos_left (show 0 < 2^r*u by rw [← hu]; omega)
  have he : 3^r*u-1+1 = 3^r*u := Nat.sub_add_cancel (by
    have : 0 < 3^r*u := by positivity
    omega)
  obtain ⟨bits,eq⟩ := (run_iff y (3^r*u-1) r).mp (by rw [he,hu]; ring)
  refine ⟨by rw [odds,bits,ones_weight],?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^r by positivity)
  rw [run_eq a,eq,he,e,hu]
  ring

private theorem larger {x n i j p v : ℕ} (small : x < n) (r : realizes n (ones i))
    (scale : 3^p*(height n i+1) = 3^v*(height x j+1))
    (budget : odds x j+v ≤ i+p) : p < v := by
  by_contra! h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk,pow_add,mul_assoc] at scale
  have eq := Nat.eq_of_mul_eq_mul_left (by positivity) scale
  have grow := allowance (show odds x j ≤ i+k by omega)
  have le : 3^(i+k)*(n+1) ≤ 3^(i+k)*(x+1) := by
    apply le_trans _ grow
    rw [← eq, mul_left_comm (2^(i+k)),pow_add 3,mul_comm (3^i),mul_assoc]
    apply Nat.mul_le_mul_left
    rw [← run_eq r]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  exact (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ small) (by positivity)).not_ge le

theorem first_run {x s n t i j m : ℕ} (r : realizes n (ones m)) (hi : i ≤ m) (hm : m ≤ t)
    (v : visit n t x s) (h : aligned n t x s i j) :
    ∃ k b, 0 < b ∧ b ≤ m ∧ k ≤ s ∧ t-m = s-k ∧
      height n m+1 = 3^b*(height x k+1) ∧
      odds x s - odds x k = odds n t - odds n m + b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [ones_add] at r
  obtain ⟨a,c⟩ := split_word.mp r
  rw [ones_len] at c
  have w := weight a
  have w' := weight c
  rw [ones_len,ones_weight] at w w'
  have cost := v.2.2.2
  obtain ⟨hit,hjs,dur,scale⟩ := h
  have co := odds_add n i (t-i)
  have cv := odds_add x j (s-j)
  rw [Nat.add_sub_of_le hit,w] at co
  rw [Nat.add_sub_of_le hjs] at cv
  have budget : odds x j+(odds x s-odds x j) ≤ i+(odds n t-odds n i) := by omega
  have lt := larger v.2.1 a scale budget
  let b := (odds x s-odds x j)-(odds n t-odds n i)
  have eq : odds x s-odds x j = (odds n t-odds n i)+b := by omega
  rw [eq,pow_add,mul_assoc] at scale
  have match0 := Nat.eq_of_mul_eq_mul_left (by positivity) scale
  obtain ⟨wy,e⟩ := along_ones c (height_pos v.1 j) match0
  have eq1 : odds x (j+d) = odds x j+d := by rw [odds_add,wy]
  have eq2 : odds n (i+d) = i+d := by rw [odds_add,w,w']
  refine ⟨j+d,b,by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [height_add,height_add,e]
  · have u := odds_add x (j+d) (s-(j+d))
    have u' := odds_add n (i+d) (t-(i+d))
    rw [Nat.add_sub_of_le hm] at u'
    rw [Nat.add_sub_of_le (by omega : j+d ≤ s)] at u
    omega

end Collatz.Interchange
