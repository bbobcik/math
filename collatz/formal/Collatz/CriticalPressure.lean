module

public import Collatz.TiltPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Critical equality for stationary gaps (Paper III, §§4.2–4.3)

Read a path from the root. A gap with index i consists of i doublings and
one odd move, hence costs i + 1 ticks. A law x assigns a probability x u to
each finite list of indices u. For example, x [0, 1] is the probability
that two consecutive gaps take one tick and two ticks, in that order.
Membership in domain imposes stationarity, consistency and finite mean.

The quantity c = rate residual x measures how much randomness per gap
remains after the corresponding ternary digits of the root are known.
The objective in Lemma 4.1 is c − Qμ, where μ = mean x and
Q = critical.t = log (3/2). At the critical price an odd tick pays exactly its time cost.
A law with no residual entropy can therefore tie the geometric law,
but only if every gap takes one tick. We use a single cylinder to
measure the proportions of the two laws, even for dependent processes.

## Route through the proof

* extreme_bound treats the two entropy cases for an extreme law.
* bound and test pass inequalities from extreme laws to general ones.
* rigidity recovers a single mixture coefficient from the probability
  of a gap of length two. The coefficient is fixed before the word.
* identify takes the two inequalities of (4.3) as inputs. Here a is the
  tick budget per gap, the reciprocal of the paper's limiting odd fraction.
* mixture_mean, tick_segment and adjacent convert the result to tick time.

The extraction of a stationary limit from finite paths and the uniform
probability estimates are in the written argument. This file begins with
the limiting law, so it has no hypothesis about an individual tree root.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Critical
open Real

/-- The law D₁ of the paper. The gap index counts doublings, so each gap has index zero. -/
def spine : Law := fun u => if u.sum = 0 then 1 else 0

/-- At this parameter `critical.law` is the geometric law G in the paper.
The stricter Tilt excludes equality. -/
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
  -- The one-gap law has expectation one on the positive integers.
  -- Thus the entire probability is at length one, encoded by index zero.
  have single := (GapEntropy.mean_one (fun i => (st.2.1 [i]).1) (mass hx) hm).1
  -- Every longer cylinder beginning with i is a subset of [i].
  -- This deals with a positive index regardless of the following gaps.
  have zero (u : List ℕ) (i : ℕ) (hi : i ≠ 0) : x (i :: u) = 0 := by
    exact le_antisymm ((marginal st i u).1.trans (by rw [single, ite_eq_right hi])) (st.2.1 _).1
  funext u
  induction u with
  | nil => simpa [spine] using st.1
  | cons i u ih =>
    by_cases hi : i = 0
    · subst i
      -- Sum over the index preceding u. Only zero can contribute, and
      -- stationarity says that the sum equals x u. Removing that leading
      -- zero therefore preserves the mass, reducing to the shorter list.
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
  -- For positive c, full_trits gives h − c ≥ log 3, with h the joint
  -- entropy rate of the gap process. Subtract this digit cost from
  -- the geometric upper bound for h. Equality leaves no slack in
  -- that bound, whose equality case forces the independent gap law.
  by_cases pos : 0 < rate residual x
  · have digit := full_trits hx ex pos
    unfold tritRate at digit
    have comp := critical.source.rigidity hx
    change rate Word.joint x ≤ log 3 - log critical.w + mean x * critical.t ∧
      (rate Word.joint x = log 3 - log critical.w + mean x * critical.t →
        x = critical.law) at comp
    rw [← price] at comp
    exact ⟨by linarith [comp.1], fun h => Or.inl (comp.2 (by linarith [comp.1]))⟩
  -- For c ≤ 0 the only remaining expense is Q times the mean.
  -- A mean strictly above one would put the objective strictly below
  -- −Q since Q is positive. This is where the second endpoint enters.
  have low := mean_ge hx
  have t := critical.t_pos
  refine ⟨by nlinarith, fun h => Or.inr (of_mean_one hx ?_)⟩
  by_contra ne
  linarith [mul_pos t (sub_pos.mpr (low.lt_of_ne (Ne.symm ne)))]

/-- The universal upper bound uses only one extreme maximizer. -/
theorem bound {x : Law} (hx : x ∈ domain) :
    rate residual x - critical.t * mean x ≤ -critical.t := by
  -- Choose an extreme maximizer of the objective over the whole domain.
  -- The original x can be dependent and need not be extreme.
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
  -- By bound, meeting the lower threshold is the same as maximizing f.
  -- This level set is compact even though the mean is unbounded on the
  -- full domain. A continuous test has compact upper levels inside it.
  let S := {z ∈ domain | -critical.t ≤ f z}
  have compactS : IsCompact S := level_compact blocks.cap blocks.upper critical.t_pos _
  have mem : x ∈ S := ⟨hx,hi⟩
  -- Maximize g on S, breaking ties by successive cylinder coordinates.
  -- The result is extreme within S. To apply extreme_bound we still
  -- need extremality among all stationary laws of finite mean.
  obtain ⟨y,hy,maximal,ex⟩ := select (show S.Nonempty from ⟨x,mem⟩) g
    (fun _ => compactS.inter_right (isClosed_le continuous_const cont))
    (fun i hi j hj k hk => aff i hi.1 j hj.1 k hk.1)
  have lift : Extreme domain y := by
    intro i hi j hj t ht ht' mix
    -- If y is a proper mixture, affinity identifies its objective
    -- with a weighted average. Both components are bounded above
    -- by −Q, so attaining −Q forces both components back into S.
    have e : -critical.t = t*f i + (1-t)*f j := by
      rw [le_antisymm hy.2 (bound hy.1)]
      unfold f
      rw [blocks.affine y hy.1 i hi j hj t ht ht' mix,
        affine_mean y hy.1 i hi j hj t ht ht' mix]
      ring
    obtain ⟨ei,ej⟩ := ExtremeSelection.split_max ht ht' (bound hi) (bound hj) e
    exact ex i ⟨hi,ei.ge⟩ j ⟨hj,ej.ge⟩ t ht ht' mix
  -- It now suffices to check the selected maximizer. The two
  -- endpoint hypotheses cover both outcomes of extreme_bound.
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
  -- The geometric probability of index one is (1 − p)p = 2/9.
  -- Scaling that coordinate by 9/2 gives an affine function with
  -- endpoint values one and zero. We have yet to show it describes
  -- all other coordinates of x.
  have pg : proportion critical.law = 1 := by
    norm_num [proportion, BaseTilt.one, BaseTilt.gap, parameter]
  have ps : proportion spine = 0 := by norm_num [proportion, spine]
  have ct : Continuous proportion := continuous_const.mul (continuous_apply _)
  have af : AffineOnLaws proportion := by
    intro i _ j _ k _ t _ _ mix
    unfold proportion
    rw [mix]
    ring
  -- Nonnegativity follows from the cylinder mass. The upper bound
  -- requires optimality. Apply test to the function proportion − 1.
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
    -- For fixed u the proposed mixture is affine in the law because
    -- the two endpoint masses are constants. Multiply its error by r
    -- so that a single test argument covers either sign. Taking r = ±1
    -- forces the error to vanish without changing the coefficient.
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
  -- The upper bound gives c ≤ Q(μ − 1) and the input gives c ≥ Q(a − 1).
  -- A strict loss of mean μ < a would contradict these inequalities.
  -- This rules out a loss of first moment in the limiting argument.
  have tight : mean x = a := by
    by_contra h
    linarith [bound hx, mul_pos critical.t_pos (sub_pos.mpr (cost.lt_of_ne h))]
  exact ⟨tight, rigidity hx (by rw [tight]; linarith)⟩

/-- Mixing gaps and mixing ticks give different proportions.
Summing the marginal identity gives the precise conversion factor. -/
theorem mixture_mean {x : Law} (hx : x ∈ domain) {l : ℝ}
    (mix : ∀ u, x u = l * critical.law u + (1-l) * spine u) :
    mean x = 1 + 2*l := by
  -- A geometric gap finishes with probability 1/3 at each tick
  -- and hence has mean three. The spine always costs one tick.
  have mg : mean critical.law = 3 := by
    have e := critical.mean_p
    rw [parameter] at e
    linarith
  have ms : HasSum (moment spine) 1 := by
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext i
    by_cases h : i = 0 <;> simp [moment, spine, h]
  -- Combine the two convergent first-moment sums term by term.
  -- The mixture identity on singleton cylinders identifies each
  -- term with x [i] times the actual length i + 1.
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
  -- Among gaps the spine has share 1 − l. Each of those gaps lasts
  -- one tick, whereas a typical geometric gap lasts three. Dividing
  -- by a = 1 + 2l gives tick shares (1 − l)/a and 3l/a, summing to one.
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
  -- A single one imposes no restriction on the next gap, so its
  -- frequency is 1/a. A pair 11 requires the next gap to take one tick.
  -- The geometric endpoint gives 1/3 and 1/9 per tick respectively.
  -- Both expressions use the same α, which can now be eliminated.
  have one := all []
  have pair := all [0]
  rw [(stationary hx).1, (stationary critical.member).1] at one
  rw [BaseTilt.one, BaseTilt.gap, parameter] at pair
  norm_num [spine] at one pair
  rw [one_div]
  linarith

end StationaryWords.Critical
