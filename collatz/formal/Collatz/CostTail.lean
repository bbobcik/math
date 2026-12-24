module

public import Collatz.SelectedMeans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing words of excessive cost

Discard the words whose total cost exceeds a fixed multiple of
length above the mean. Both their mass and their entropy per gap vanish
at an extreme stationary law.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- Select any event on the first n gaps. Keep the entire future so
that the selected distribution may subsequently be shifted. -/
theorem restrict_words (n : ℕ) (p : Law) (h : Part p p) (e : Word n → Prop)
    [de : DecidablePred e] : ∃ q, Part p q ∧ ∀ u, q (Word.list n u) =
      if e u then p (Word.list n u) else 0 := by
  induction n generalizing p with
  | zero =>
    by_cases he : e ()
    · refine ⟨p, h, ?_⟩
      intro u
      change Unit at u
      cases u
      simp [he]
    · refine ⟨0, ⟨fun w => ⟨le_rfl, (h.dom w).1⟩, fun w => by simp⟩, ?_⟩
      intro u
      change Unit at u
      cases u
      simp [he]
  | succ n ih =>
    have child (i : ℕ) : Part (fun w => p (i :: w)) (fun w => p (i :: w)) :=
      ⟨fun w => h.dom _, fun w => h.right (i :: w)⟩
    let dec (i : ℕ) : DecidablePred (fun u : Word n => e (i, u)) := fun u => de (i, u)
    choose q good eq using fun i => @ih _ (child i) (fun u => e (i, u)) (dec i)
    have mass : Summable (fun i => q i []) := Summable.of_nonneg_of_le
      (fun i => ((good i).dom []).1) (fun i => ((good i).dom []).2) (h.right []).summable
    let r : Law := fun w => match w with
      | [] => ∑' i, q i []
      | i :: v => q i v
    refine ⟨r, ⟨?_, ?_⟩, fun u => eq u.1 u.2⟩
    · rintro (_|⟨i, v⟩)
      · exact ⟨mass.hasSum.nonneg (fun i => ((good i).dom []).1),
          hasSum_le (fun i => ((good i).dom []).2) mass.hasSum (h.right [])⟩
      · exact (good i).dom v
    · rintro (_|⟨i, v⟩)
      · exact mass.hasSum
      · exact (good i).right v

/-- Total mass of the fair geometric reference law on n gaps. -/
theorem fair_mass (n : ℕ) :
    HasSum (fun u => exp (-log 2 * Word.ticks n u)) 1 := by
  have one : HasSum (fun i : ℕ => exp (-log 2 * ((i : ℝ) + 1))) 1 := by
    have a := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
      (by norm_num)).mul_right (2 : ℝ)⁻¹
    norm_num at a
    apply a.congr_fun
    intro i
    rw [mul_add, mul_one, exp_add, mul_comm (-log 2), exp_natCast_mul, exp_neg,
        exp_log (by norm_num)]
    simp only [one_div]
  induction n with
  | zero => change HasSum (fun _ : Unit => exp (-log 2 * 0)) 1; simp
  | succ n ih =>
    apply sum_rows (f := fun u : ℕ × Word n => exp (-log 2 * Word.ticks (n + 1) u))
      (fun _ => (exp_pos _).le) _ one
    intro i
    simpa only [Word.ticks, mul_add, exp_add, mul_one] using
      ih.mul_left (exp (-log 2 * ((i : ℝ) + 1)))

/-- For any selection, one extra nat and the binary description cost
bound the entropy of its subprobability distribution. -/
theorem Part.entropy_cost {p q : Law} (hp : p ∈ domain) (h : Part p q) (n : ℕ) :
    Word.joint q n ≤ 1 + log 2 * (∑' u, q (Word.list n u) * Word.ticks n u) := by
  have mass : HasSum (fun u => q (Word.list n u)) (q []) := h.extensions n []
  have cross := (h.cost_sum hp n).mul_left (-log 2)
  have est := GapEntropy.compare (fun _ => (h.dom _).1) (fun _ => exp_pos _)
    ((h.dom []).2.trans ((stationary hp).2.1 []).2) mass (fair_mass n)
    (cross.congr_fun (by intro u; rw [log_exp]; ring))
  unfold Word.joint
  rw [(h.cost_sum hp n).tsum_eq]
  linarith [est.2, (h.dom []).1]

/-- Every part concentrated on over-budget words has vanishing mass,
mean cost contribution and entropy contribution per gap. -/
theorem high_cost {p : Law} (hp : p ∈ domain) (ext : Extreme domain p)
    {a : ℝ} (ha : mean p < a) {f : ℕ → Law} (h : ∀ n, Part p (f n))
    (over : ∀ n u, 0 < f n (Word.list n u) → a * n ≤ Word.ticks n u) :
    Tendsto (fun n => f n []) atTop (𝓝 0) ∧
    Tendsto (fun n => Word.joint (f n) n / n) atTop (𝓝 0) := by
  let c (n : ℕ) := ∑' u, f n (Word.list n u) * Word.ticks n u
  have lim : Tendsto (fun n => c n / n - f n [] * mean p) atTop (𝓝 0) :=
    selected_cost hp ext h
  -- The selected mass must vanish before we can discard its contribution to cost.
  have mass : Tendsto (fun n => f n []) atTop (𝓝 0) := by
    have d := lim.div_const (a - mean p)
    rw [zero_div] at d
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
      (Eventually.of_forall fun n => ((h n).dom []).1)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have total : HasSum (fun u => f n (Word.list n u)) (f n []) := (h n).extensions n []
    have low : f n [] * (a * n) ≤ c n := by
      apply hasSum_le _ (total.mul_right _) ((h n).cost_sum hp n).summable.hasSum
      intro u
      rcases ((h n).dom (Word.list n u)).1.eq_or_lt with e | e
      · simp [← e]
      exact mul_le_mul_of_nonneg_left (over n u e) e.le
    have le : f n [] * a ≤ c n / n :=
      (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by rwa [mul_assoc])
    exact (le_div_iff₀ (sub_pos.mpr ha)).mpr (by linarith)
  refine ⟨mass, ?_⟩
  have cost : Tendsto (fun n => c n / n) atTop (𝓝 0) := by
    simpa only [sub_add_cancel, zero_mul, add_zero] using lim.add (mass.mul_const (mean p))
  have upper := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add (cost.const_mul (log 2))
  rw [mul_zero, add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
  · intro n
    exact div_nonneg (tsum_nonneg fun u => negMulLog_nonneg (((h n).dom _).1)
      (((h n).dom _).2.trans ((stationary hp).2.1 _).2)) (Nat.cast_nonneg _)
  intro n
  dsimp only
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (Part.entropy_cost hp (h n) n) (Nat.cast_nonneg _)

/-- The entropy lost by deleting all words above a linear budget
is sublinear. No bounded alphabet or independence is assumed. -/
theorem entropy_tail {p : Law} (hp : p ∈ domain) (ext : Extreme domain p)
    {a : ℝ} (ha : mean p < a) :
    Tendsto (fun n : ℕ => (∑' u, if a * n < Word.ticks n u then
      negMulLog (p (Word.list n u)) else 0) / n) atTop (𝓝 0) := by
  have st := stationary hp
  have self : Part p p := ⟨fun w => ⟨(st.2.1 w).1, le_rfl⟩, fun w => (st.2.2 w).2⟩
  choose f h eq using fun n => restrict_words n p self (fun u => a * n < Word.ticks n u)
  have over (n : ℕ) (u : Word n) (pos : 0 < f n (Word.list n u)) :
      a * n ≤ Word.ticks n u := by
    rw [eq] at pos
    split at pos
    · exact le_of_lt (by assumption)
    · exact (lt_irrefl _ pos).elim
  apply (high_cost hp ext ha h over).2.congr
  intro n
  unfold Word.joint
  congr 1
  apply tsum_congr
  intro u
  rw [eq]
  split <;> simp

end StationaryWords
