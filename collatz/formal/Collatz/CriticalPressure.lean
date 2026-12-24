module

public import Collatz.TiltPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the critical price an odd tick pays exactly its time cost.
A law with no residual entropy can therefore tie the geometric law,
but only if every gap takes one tick. We use a single cylinder to
measure the proportions of the two laws, even for dependent processes. -/

@[expose] public section
noncomputable section
namespace StationaryWords.Critical
open Real

/-- The gap index counts doublings, so the all-odd path has index zero. -/
def spine : Law := fun u => if u.sum = 0 then 1 else 0

/-- This parameter belongs to BaseTilt. The stricter Tilt excludes equality. -/
def critical : BaseTilt := ⟨3/2, by norm_num⟩

/-- The stopping probability is one third. -/
theorem parameter : critical.p = 1/3 := by norm_num [BaseTilt.p, critical]

/-- At the boundary the price per tick equals the reward per odd step. -/
theorem price : critical.t = log critical.w := by
  unfold BaseTilt.t
  congr 1
  norm_num [critical]

/-- A mean of one leaves no mass for a positive number of doublings.
Stationarity then determines cylinders of arbitrary length. -/
theorem of_mean_one {x : Law} (hx : x ∈ domain) (h : mean x = 1) : x = spine := by
  have st := stationary hx
  have hm := moment_sum hx
  rw [h] at hm
  have single := (GapEntropy.mean_one (fun i => (st.2.1 [i]).1) (mass hx) hm).1
  have zero (u : List ℕ) (i : ℕ) (hi : i ≠ 0) : x (i :: u) = 0 := by
    exact le_antisymm ((marginal st i u).1.trans (by rw [single, ite_eq_right hi])) (st.2.1 _).1
  funext u
  induction u with
  | nil => simpa [spine] using st.1
  | cons i u ih =>
    by_cases hi : i = 0
    · subst i
      have e : HasSum (fun j => x (j :: u)) (x (0 :: u)) := by
        convert hasSum_ite_eq (0 : ℕ) (x (0 :: u)) using 1
        funext j
        by_cases hj : j = 0
        · simp [hj]
        · simp [hj, zero u j hj]
      rw [e.unique (st.2.2 u).1, ih]
      simp [spine]
    · rw [zero u i hi]
      simp [spine, hi]

/-- Positive residual entropy forces full ternary entropy. In the other
case equality forces the smallest possible mean. -/
theorem extreme_bound {x : Law} (hx : x ∈ domain) (ex : Extreme domain x) :
    rate residual x - critical.t * mean x ≤ -critical.t ∧
    (-critical.t ≤ rate residual x - critical.t * mean x →
      x = critical.law ∨ x = spine) := by
  by_cases pos : 0 < rate residual x
  · have digit := full_trits hx ex pos
    unfold tritRate at digit
    have comp := critical.source.rigidity hx
    change rate Word.joint x ≤ log 3 - log critical.w + mean x * critical.t ∧
      (rate Word.joint x = log 3 - log critical.w + mean x * critical.t →
        x = critical.law) at comp
    rw [← price] at comp
    exact ⟨by linarith [comp.1], fun h => Or.inl (comp.2 (by linarith [comp.1]))⟩
  have low := mean_ge hx
  have t := critical.t_pos
  refine ⟨by nlinarith, fun h => Or.inr (of_mean_one hx ?_)⟩
  by_contra ne
  linarith [mul_pos t (sub_pos.mpr (low.lt_of_ne (Ne.symm ne)))]

/-- The universal upper bound uses only one extreme maximizer. -/
theorem bound {x : Law} (hx : x ∈ domain) :
    rate residual x - critical.t * mean x ≤ -critical.t := by
  obtain ⟨z,hz,maximal,ex⟩ := optimizer blocks.cap blocks.upper blocks.affine critical.t_pos
  exact (maximal hx).trans (extreme_bound hz ex).1

/-- A continuous affine test on the maximizing face attains its maximum
at one of the two candidate laws. Neither test nor maximizer is fixed
in advance. -/
theorem test {x : Law} (hx : x ∈ domain)
    (hi : -critical.t ≤ rate residual x - critical.t * mean x)
    (g : Law → ℝ) (cont : Continuous g) (aff : AffineOnLaws g)
    (a : g critical.law ≤ 0) (b : g spine ≤ 0) : g x ≤ 0 := by
  let f (z : Law) := rate residual z - critical.t * mean z
  let S := {z ∈ domain | -critical.t ≤ f z}
  have compactS : IsCompact S := level_compact blocks.cap blocks.upper critical.t_pos _
  have mem : x ∈ S := ⟨hx,hi⟩
  obtain ⟨y,hy,maximal,ex⟩ := select (show S.Nonempty from ⟨x,mem⟩) g
    (fun _ => compactS.inter_right (isClosed_le continuous_const cont))
    (fun i hi j hj k hk => aff i hi.1 j hj.1 k hk.1)
  have lift : Extreme domain y := by
    intro i hi j hj t ht ht' mix
    have e : -critical.t = t*f i + (1-t)*f j := by
      rw [le_antisymm hy.2 (bound hy.1)]
      unfold f
      rw [blocks.affine y hy.1 i hi j hj t ht ht' mix,
        affine_mean y hy.1 i hi j hj t ht ht' mix]
      ring
    obtain ⟨ei,ej⟩ := ExtremeSelection.split_max ht ht' (bound hi) (bound hj) e
    exact ex i ⟨hi,ei.ge⟩ j ⟨hj,ej.ge⟩ t ht ht' mix
  apply (maximal mem).trans
  rcases (extreme_bound hy.1 lift).2 hy.2 with h | h
  · exact h.symm ▸ a
  · exact h.symm ▸ b

/-- The cylinder [1] means one doubling and then one odd step.
Its geometric probability is 2/9 and its spine probability is zero. -/
def proportion (x : Law) : ℝ := 9/2 * x [1]

/-- One coefficient works simultaneously for every cylinder.
Testing both signs of each affine discrepancy avoids an appeal to
an infinite-dimensional separation theorem. -/
theorem rigidity {x : Law} (hx : x ∈ domain)
    (hi : -critical.t ≤ rate residual x - critical.t * mean x) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∀ u, x u = l * critical.law u + (1-l) * spine u := by
  have pg : proportion critical.law = 1 := by
    norm_num [proportion, BaseTilt.one, BaseTilt.gap, parameter]
  have ps : proportion spine = 0 := by norm_num [proportion, spine]
  have ct : Continuous proportion := continuous_const.mul (continuous_apply _)
  have af : AffineOnLaws proportion := by
    intro i _ j _ k _ t _ _ mix
    unfold proportion
    rw [mix]
    ring
  refine ⟨proportion x, mul_nonneg (by norm_num) ((stationary hx).2.1 [1]).1, ?_, ?_⟩
  · apply sub_nonpos.mp
    apply test hx hi (fun y => proportion y - 1) (ct.sub continuous_const)
    · intro i hi j hj k hk t ht ht' mix
      dsimp only
      rw [af i hi j hj k hk t ht ht' mix]
      ring
    · simp [pg]
    · simp [ps]
  · intro u
    have both (r : ℝ) :
        r * (x u - (proportion x * critical.law u + (1-proportion x) * spine u)) ≤ 0 := by
      apply test hx hi (fun y => r * (y u -
        (proportion y * critical.law u + (1-proportion y) * spine u)))
      · exact continuous_const.mul ((continuous_apply _).sub
          ((ct.mul continuous_const).add ((continuous_const.sub ct).mul continuous_const)))
      · intro i hi j hj k hk t ht ht' mix
        dsimp only
        rw [mix u, af i hi j hj k hk t ht ht' mix]
        ring
      · simp [pg]
      · simp [ps]
    linarith [both 1, both (-1)]

/-- If a limit of cyclic samples meets the counting bound with tick
budget a per gap, no part of that budget can disappear in the limit.
The same mixture describes every finite test of the limiting gaps. -/
theorem identify {x : Law} {a : ℝ} (hx : x ∈ domain) (cost : mean x ≤ a)
    (large : (a - 1) * critical.t ≤ rate residual x) :
    mean x = a ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      ∀ u, x u = l * critical.law u + (1-l) * spine u := by
  have tight : mean x = a := by
    by_contra h
    linarith [bound hx, mul_pos critical.t_pos (sub_pos.mpr (cost.lt_of_ne h))]
  exact ⟨tight, rigidity hx (by rw [tight]; linarith)⟩

/-- Mixing gaps and mixing ticks give different proportions.
Summing the marginal identity gives the precise conversion factor. -/
theorem mixture_mean {x : Law} (hx : x ∈ domain) {l : ℝ}
    (mix : ∀ u, x u = l * critical.law u + (1-l) * spine u) :
    mean x = 1 + 2*l := by
  have mg : mean critical.law = 3 := by
    have e := critical.mean_p
    rw [parameter] at e
    linarith
  have ms : HasSum (moment spine) 1 := by
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext i
    by_cases h : i = 0 <;> simp [moment, spine, h]
  have s := ((moment_sum critical.member).mul_left l).add (ms.mul_left (1-l))
  rw [mg, show l*3+(1-l)*1 = 1+2*l by ring] at s
  apply (moment_sum hx).unique
  apply s.congr_fun
  intro i
  simp only [moment, mix]
  ring

/-- For a pattern that starts and ends with an odd move, the intervening
complete gaps form a cylinder u. Its mass per tick is the cylinder
probability divided by the mean gap. One tick coefficient works for
all such cylinders, including the empty list for the single bit 1. -/
theorem tick_segment {x : Law} {a : ℝ} (hx : x ∈ domain) (cost : mean x ≤ a)
    (large : (a - 1) * critical.t ≤ rate residual x) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ ∀ u,
      x u / a = (1-α) * (critical.law u / 3) + α * spine u := by
  obtain ⟨eq,l,h0,h1,mix⟩ := identify hx cost large
  have ha := eq.symm.trans (mixture_mean hx mix)
  have pos : 0 < a := by linarith
  refine ⟨(1-l)/a, div_nonneg (by linarith) pos.le,
    (div_le_iff₀ pos).mpr (by linarith), ?_⟩
  intro u
  rw [mix u]
  field_simp
  rw [ha]
  ring

/-- The gap list [0] encodes an immediate second one. Eliminate the
mixing parameter between the limiting frequencies of 1 and 11. -/
theorem adjacent {x : Law} {a : ℝ} (hx : x ∈ domain) (cost : mean x ≤ a)
    (large : (a - 1) * critical.t ≤ rate residual x) :
    x [0] / a = (4 * (1/a) - 1) / 3 := by
  obtain ⟨α,_,_,all⟩ := tick_segment hx cost large
  have one := all []
  have pair := all [0]
  rw [(stationary hx).1, (stationary critical.member).1] at one
  rw [BaseTilt.one, BaseTilt.gap, parameter] at pair
  norm_num [spine] at one pair
  rw [one_div]
  linarith

end StationaryWords.Critical
