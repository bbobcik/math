module

public import Interchange.Coins

/-! The multiplier is always relative to the beginning of the
infinite word under construction. Resetting it to one between
blocks would lose the uniform bound. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def slope (w : Word) : ℝ := 3^w.count true / 2^w.length

@[simp] theorem slope_nil : slope [] = 1 := by simp [slope]
theorem slope_pos (w : Word) : 0 < slope w := by unfold slope; positivity
theorem slope_append (u v : Word) : slope (u++v) = slope u * slope v := by
  simp only [slope,List.length_append,List.count_append,pow_add,div_mul_div_comm]

theorem slope_range {w : Word} {n : ℕ} (h : w.length ≤ n) :
    1 ≤ slope w * 2^n ∧ slope w ≤ 2^n := by
  unfold slope
  have two := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact two.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (2*2:ℝ)^w.count true := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (2*2:ℝ)^w.length := pow_le_pow_right₀ (by norm_num) List.count_le_length
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right two (by positivity)

def bounded (n : ℕ) (u : Word) := 1 ≤ slope u * 2^n ∧ slope u ≤ 2^n

theorem bounded.add {u v : Word} {n m : ℕ} (a : bounded n u) (b : bounded m v) :
    bounded (n+m) (u++v) := by
  unfold bounded
  rw [slope_append,pow_add]
  refine ⟨?_,mul_le_mul a.2 b.2 (slope_pos _).le (by positivity)⟩
  rw [mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le a.1 b.1

def restores (u w : Word) :=
  if 1 ≤ slope u then w.count true ≤ 3024 else 3200 ≤ w.count true

def source (u : Word) := if 1 ≤ slope u then cool else warm

theorem restored {u w : Word} (h : bounded 4800 u) (len : w.length = 4800)
    (test : restores u w) : bounded 4800 (u++w) := by
  have b := slope_range len.le
  unfold bounded
  rw [slope_append]
  unfold restores at test
  split at test
  · rename_i high
    have low : slope w ≤ 1 := by
      rw [slope,len,div_le_iff₀ (by positivity),one_mul]
      apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) test).trans
      exact_mod_cast (show (3:ℕ)^3024 ≤ 2^4800 by decide +kernel)
    rw [mul_assoc]
    exact ⟨one_le_mul_of_one_le_of_one_le high b.1,
      (mul_le_of_le_one_right (slope_pos _).le low).trans h.2⟩
  · rename_i low
    have high : 1 ≤ slope w := by
      rw [slope,len,le_div_iff₀ (by positivity),one_mul]
      apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) test)
      exact_mod_cast (show (2:ℕ)^4800 ≤ 3^3200 by decide +kernel)
    rw [mul_right_comm]
    exact ⟨one_le_mul_of_one_le_of_one_le h.1 high,
      (mul_le_of_le_one_left (slope_pos _).le (le_of_not_ge low)).trans b.2⟩

theorem source_loss (u : Word) :
    ((source u).batch 4800).prob (fun w => ¬ restores u w) ≤ 1/1000 := by
  unfold source restores
  by_cases h : 1 ≤ slope u
  · simp only [h,↓reduceIte]; exact cool_loss
  · simp only [h,↓reduceIte]; exact warm_loss

theorem accepted {D : Law} {P : Word → Prop} {r : ℝ}
    (loss : D.prob (fun w => ¬ P w) ≤ r) (hr : r < 1) : 0 < D.prob P := by
  linarith [D.complement P]

def baseLaw (u : Word) :=
  ((source u).batch 4800).keep (restores u) (accepted (source_loss u) (by norm_num))

theorem base_contract (u : Word) :
    Contracts (baseLaw u) 4800 (1/5+1/1000) (1/1000) := by
  apply Contracts.decrease
    (Contracts.condition (e := 1/1000) (source u).contracted (by norm_num)
      (source_loss u) (by norm_num) (by norm_num) (accepted (source_loss u) (by norm_num)))
    <;> norm_num

end Collatz.Interchange
