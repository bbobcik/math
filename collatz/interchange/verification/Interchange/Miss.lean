module

public import Interchange.Opening
public import Interchange.FirstRun

/-! A positive shift at the later cut leaves no room for an opening
match. The lower bound from the first 990 visitor bits survives
regardless of the remaining 921 bits. -/
@[expose] public section
namespace Collatz.Interchange.Example

set_option exponentiation.threshold 2048

theorem lower_after {x y u b i r : ℕ} (a : 3^odds x i*u ≤ 3^b*(height x i+1))
    (endpt : height x (i+r) = y) :
    3^odds x (i+r)*u ≤ 3^b*(2^r*(y+1)) := by
  let w := InverseTree.forwardBits r (height x i)
  have len : w.length = r := InverseTree.forwardBits_length _ _
  have h := (shifted_iff w (height x i) y).mpr (by
    rw [len,← height_add]
    exact ⟨rfl,endpt⟩)
  rw [len] at h
  have g : 3^odds (height x i) r*(height x i+1) ≤ 2^r*(y+1) := by
    rw [h]
    exact Nat.le_add_right _ _
  rw [odds_add,add_comm,pow_add,mul_assoc]
  apply (Nat.mul_le_mul_left _ a).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ g

private theorem clash {y z u b p d : ℕ}
    (a : 3^p*u ≤ 3^b*(2^921*(y+1)))
    (h : 2^921*(z+1) < 3^1551*u)
    (e : z+1 = 3^d*(y+1)) (cost : p+d = 1551+b) : False := by
  have lo := Nat.mul_le_mul_left (3^d) a
  rw [← mul_assoc,← pow_add,add_comm d,cost,pow_add,mul_comm (3^1551),mul_assoc,
      mul_left_comm (3^d) (3^b),mul_left_comm (3^d) (2^921),← e] at lo
  exact h.not_ge (Nat.le_of_mul_le_mul_left lo (by positivity))

private theorem strict {n u : ℕ} (r : realizes (height n 994) (ones 921))
    (e : height n 994+34 = 3^630*u) : 2^921*(height n 1915+1) < 3^1551*u := by
  change 2^921*(height n (994+921)+1) < 3^(921+630)*u
  rw [height_add,run_eq r,pow_add,mul_assoc,← e]
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (by decide : 1 < 34) _) (by positivity)

theorem misses {n x s : ℕ} (a : realizes n (record plus)) (v : visit n 2016 x s)
    {j : ℕ} (al : aligned n 2016 x s 1915 j)
    (gt : odds n 2016 - odds n 1915 < odds x s - odds x j) :
    ∀ i ≤ 4, ¬ ∃ l, aligned n 2016 x s i l := by
  rintro i hi ⟨l,h⟩
  obtain ⟨f,r⟩ := split a
  have run := (split_word.mp r).1
  have start := (split_word.mp (show realizes n (ones 4 ++ repeated 90 lap) from f)).1
  obtain ⟨k,b,lo,top,hk,dur,eq,ex⟩ := first_run start hi (by decide) v h
  obtain ⟨u,_,hu,hf⟩ := unit f
  rw [show height n 4+34 = height n 4+1+33 from rfl,eq] at hu
  have e : j = k+(990+921) := by have := al.2.2.1; clear * - this hk dur; omega
  have lower := lower_after (barrier lo top hu) (y := height x j)
    (r := 921) (by rw [← height_add,← e])
  let d := odds x s - odds x j - (odds n 2016 - odds n 1915)
  have sd : odds x s - odds x j = odds n 2016 - odds n 1915 + d := by clear * - d gt; omega
  have scale := al.2.2.2
  rw [sd,pow_add,mul_assoc] at scale
  have later := Nat.eq_of_mul_eq_mul_left (by positivity) scale
  apply clash lower (strict run hf) later
  have early : odds n 4 = 4 := weight start
  have middle : odds n 1915 = 1555 := by
    have pr := weight run
    have pf := weight f
    rw [lengths.1,lengths.2.1] at pf
    rw [ones_len,ones_weight] at pr
    change odds n (994+921) = _
    rw [odds_add,pf,pr]
  have nj := odds_add n 1915 101
  change odds n 2016 = _ at nj
  have xj := odds_add x j (s-j)
  rw [Nat.add_sub_of_le al.2.1] at xj
  have xk := odds_add x k (990+921)
  rw [← e] at xk
  rw [early] at ex
  rw [middle] at sd nj
  clear * - nj xj xk ex sd
  omega

theorem match_miss {n : ℕ} (a : realizes n (record plus)) : matchAndMiss n 2016 4 1915 := by
  intro x s v
  have h := positive (split_word.mp a).1 (by decide +kernel) (x := x) (s := s)
  rw [lengths.2.2.2.1] at h
  obtain ⟨j,al,gt,_⟩ := h v
  exact ⟨misses a v al gt,j,al,gt⟩

end Collatz.Interchange.Example
