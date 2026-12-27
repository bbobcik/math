module

public import Interchange.Parse

/-! Use a common base 9/8 for three different comparisons. It is the
multiplier of 011, is smaller than the multiplier of a one, and its
square times the multiplier of 01 is at most one. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def confined (C : ℝ) (w : Word) :=
  ∀ u v z : Word, w = u ++ v ++ z → slope v ≤ C ∧ 1 ≤ slope v*C

theorem Band.confined {n m t : ℕ} {H C : ℝ} (b : Band n m t H C)
    {w : Word} (h : realizes n w) (len : w.length = t) : confined C w := by
  rintro u v z rfl
  have a := (split_word.mp h).1
  have low := gain_word (split_word.mp a).1
  have high := gain_word a
  rw [slope_append] at high
  have l := b.whole u.length (by simp only [← len,List.length_append]; omega)
  have r := b.whole (u++v).length (by simp only [← len,List.length_append]; omega)
  rw [← low] at high
  rw [high] at r
  exact ⟨(le_mul_of_one_le_left (slope_pos v).le l.1).trans r.2,
    r.1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left l.2 (slope_pos _).le)⟩

theorem confined.part {w z : Word} {C : ℝ} (b : confined C w) (l r : Word)
    (eq : w = l ++ z ++ r) : confined C z := by
  rintro u v a rfl
  apply b (l++u) v (a++r)
  simp only [eq,List.append_assoc]

def baseRate : ℝ := 9/8
theorem base_gt : 1 < baseRate := by norm_num [baseRate]
theorem rate_pos : 0 < baseRate := zero_lt_one.trans base_gt

theorem decay {w : Word} (h : tailWord w) : baseRate^w.length * slope w ≤ 1 := by
  have step (u v : Word) (x : baseRate^u.length*slope u ≤ 1)
      (y : baseRate^v.length*slope v ≤ 1) :
      baseRate^(u++v).length*slope (u++v) ≤ 1 := by
    rw [List.length_append,pow_add,slope_append,mul_mul_mul_comm]
    simpa using mul_le_mul x y (mul_nonneg (pow_nonneg rate_pos.le _) (slope_pos v).le) zero_le_one
  refine tail_induction (P := fun w => baseRate^w.length * slope w ≤ 1)
    (by simp) (fun w _ a => step [false] w ?_ a) (fun w _ a => step [false,true] w ?_ a) h
  all_goals norm_num [baseRate,slope]

theorem group_gain (r : ℕ) :
    slope (repeated r lead) = baseRate^r ∧ (repeated r lead).length = 3*r := by
  induction r with
  | zero => simp [repeated]
  | succ r ih =>
    have e : repeated (r+1) lead = lead ++ repeated r lead := by
      simp only [repeated,List.replicate_succ,List.flatten_cons]
    rw [e,slope_append,List.length_append,ih.1,ih.2,pow_succ',Nat.mul_succ]
    exact ⟨by rw [show slope lead = baseRate by norm_num [slope,lead,baseRate]],
      by rw [show lead.length = 3 by rfl,Nat.add_comm]⟩

theorem shorter {C : ℝ} {a D : ℕ} (h : C < baseRate^D) (l : baseRate^a ≤ C) : a ≤ D :=
  le_of_not_gt fun gt => (l.trans_lt h).not_ge (pow_le_pow_right₀ base_gt.le gt.le)

theorem confined.runs {C : ℝ} {D : ℕ} {w : Word} (b : confined C w)
    (h : C < baseRate^D) : runs w D := by
  rintro u v bit k e
  obtain ⟨lo,hi⟩ := b u _ v e
  apply shorter h
  cases bit
  · have eq : slope (List.replicate k false) = 1/2^k := by simp [slope,List.count_replicate]
    rw [eq,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,one_mul] at hi
    exact (pow_le_pow_left₀ rate_pos.le (by norm_num [baseRate]) _).trans hi
  · have eq : slope (List.replicate k true) = ((3:ℝ)/2)^k := by simp [slope,div_pow]
    rw [eq] at lo
    exact (pow_le_pow_left₀ rate_pos.le (by norm_num [baseRate]) _).trans lo


theorem confined.full_length {C : ℝ} {D : ℕ} {w : Word} (b : confined C w)
    (h : C < baseRate^D) (a : full w) : w.length ≤ 5*D := by
  obtain ⟨r,k,t,_,ht,_,rfl⟩ := a
  have lg := (b [] (repeated r lead) (ones k ++ t) (by simp)).1
  rw [(group_gain r).1] at lg
  have rg := shorter h lg
  have lk := b.runs h (repeated r lead) t true k rfl
  have ut := (b (repeated r lead ++ ones k) t [] (by simp)).2
  have lt : baseRate^t.length ≤ C := by
    apply le_of_mul_le_mul_right _ (slope_pos t)
    apply (decay ht).trans
    rwa [mul_comm C]
  have rt := shorter h lt
  rw [List.length_append,List.length_append,(group_gain r).2,ones_len]
  omega

theorem full.positive {w : Word} (a : full w) : 0 < w.length := by
  obtain ⟨r,k,t,l,_,_,rfl⟩ := a
  rw [List.length_append,List.length_append,(group_gain r).2]
  omega

theorem confined.members {C : ℝ} {D : ℕ} {w : Word} (b : confined C w)
    (h : C < baseRate^D) {rs : List Word} {m : ℕ} (e : w = ones m ++ rs.flatten)
    (f : ∀ r ∈ rs, full r) : ∀ r ∈ rs, full r ∧ r.length ≤ 5*D := by
  intro r hr
  have a := f r hr
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hr
  exact ⟨a,(b.part (ones m ++ u.flatten) v.flatten (z := r) (by simp [e])).full_length h a⟩

end Collatz.Interchange
