module

public import Collatz.ConditionalActivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing masked histories with stationary digits

Compare a trit window with the stationary trits at the shifted
origin. They are interchangeable only after the intervening gaps are
known. Masking the high-entropy histories isolates the cost of this
extra conditioning by submodularity.
-/

@[expose] public section
noncomputable section
namespace Information.Sample
open Real Finset StationaryWords
variable {X I J A : Type} [DecidableEq I] [DecidableEq J] [DecidableEq A]
    (s : Sample X) (e : X → I) (past : X → J)

/-- Revealing more history reduces expected conditional entropy. -/
theorem refine_after (known : Knows past e) (a : X → A) : s.after past a ≤ s.after e a := by
  have t := s.submodular past (fun x => (e x, a x)) e (fun x => (past x, a x))
    known (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ h b => Prod.ext h (Prod.mk.inj b).2)
  unfold after
  linarith

/-- Two finite observations are equivalent relative to known data
when their equality tests agree on each history. -/
theorem after_eq {B : Type} [DecidableEq B] (a : X → A) (b : X → B)
    (same : ∀ x y, e x = e y → (a x = a y ↔ b x = b y)) :
    s.after e a = s.after e b := by
  unfold after
  congr 1
  apply le_antisymm <;> apply s.mono <;> intro x y h <;> simp only [Prod.mk.injEq] at h ⊢
  · exact ⟨h.1, (same x y h.1).mpr h.2⟩
  exact ⟨h.1, (same x y h.1).mp h.2⟩

/-- Hide the observation where the history flag is false. -/
def masked [Zero A] (flag : I → Bool) (a : X → A) (x : X) := if flag (e x) then a x else 0

/-- Whatever is gained by refining the history for a masked observation
is also gained for the original observation. -/
theorem mask_gain [Zero A] (known : Knows past e) (flag : I → Bool) (a : X → A) :
    s.after e (masked e flag a) - s.after past (masked e flag a) ≤
      s.after e a - s.after past a := by
  have t := s.submodular (fun x => (past x, masked e flag a x)) (fun x => (e x, a x))
    (fun x => (e x, masked e flag a x)) (fun x => (past x, a x))
    (fun x y h => Prod.ext (known x y (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (by intro x y h; obtain ⟨u, v⟩ := Prod.mk.inj h; simp [masked, u, v])
    (fun _ _ h b => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj b).2)
  unfold after
  linarith

/-- The mask leaves the conditional entropy unchanged or sets it to zero. -/
theorem masked_chain [Zero A] [Fintype A] (flag : I → Bool) (a : X → A) :
    HasSum (fun i => s.weight e i * (if flag i then FiniteEntropy.H (s.cond e a i) else 0))
      (s.after e (masked e flag a)) := by
  apply (s.chain e _).congr_fun
  intro i
  rcases (s.weight_pos e i).eq_or_lt with z | live
  · simp [← z]
  by_cases h : flag i = true
  · have eq : s.cond e (masked e flag a) i = s.cond e a i := by
      funext y
      rw [s.recode e a _ i id (by intro x hx; simp [masked, hx, h])]
      simp
    rw [eq, ite_eq_left h]
  have eq (y : A) : s.cond e (masked e flag a) i y = if (0 : A) = y then 1 else 0 := by
    rw [s.recode e a _ i (fun _ => 0) (by intro x hx; simp [masked, hx, h])]
    by_cases b : (0 : A) = y <;> simp [b, s.cond_sum e a live]
  simp [h, FiniteEntropy.H, eq, apply_ite Real.negMulLog]

/-- Compute selected mass either before or after grouping by history. -/
theorem flag_sum (flag : I → Bool) :
    HasSum (fun i => if flag i then s.weight e i else 0)
      (s.weight (flag ∘ e) true) := by
  let f (z : I × X) := if flag z.1 then (if e z.2 = z.1 then s.p z.2 else 0) else 0
  have t : HasSum f (s.weight (flag ∘ e) true) := by
    apply StationaryWords.sum_cols _ _ (ObservedEntropy.fiber _ s.total.summable _)
    · intro z; unfold f; split <;> [split;skip] <;> simp [s.pos]
    intro x
    apply (hasSum_ite_eq' (e x) (if flag (e x) then s.p x else 0)).congr_fun
    intro i
    by_cases b : e x = i <;> simp [f, b]
  apply t.prod_fiberwise
  intro i
  by_cases b : flag i = true
  · simpa only [weight, f, b, ↓reduceIte] using ObservedEntropy.fiber e s.total.summable i
  simp [f, b]

variable {K : ℕ} {p : Law}

omit [DecidableEq I] in
/-- On any selection known from the past, predicting the recoded
observation from its stationary marginal costs at most the selected
fraction times K times the rate, plus the unconditional excess. -/
theorem masked_bound (known : Knows past e) (flag : I → Bool)
    (z v : X → ZMod (3 ^ K)) (marg : ObservedEntropy.dist v s.p = digitLaw p K)
    (same : ∀ x y, past x = past y → (z x = z y ↔ v x = v y)) :
    s.after past (masked e flag z) ≤
      s.weight (flag ∘ e) true * (K * tritRate p) + excessMean p K := by
  let f := flag ∘ e
  have eq := s.after_eq past (masked e flag z) (masked f id v) (by
    intro x y h
    simp only [masked, f, Function.comp_apply, id_eq, known x y h]
    split <;> simp [same x y h])
  rw [eq]
  apply (s.refine_after f past (fun x y h => congrArg flag (known x y h)) _).trans
  have mass := (s.flag_sum f id).mul_right (K * tritRate p)
  have ex := s.tower f v (excess p K)
  rw [marg] at ex
  apply hasSum_le _ (s.masked_chain f id v) (mass.add ex)
  intro i
  have pos := s.weight_pos f i
  have cost := mul_nonneg pos (sum_nonneg (s := univ) fun y _ =>
    mul_nonneg (s.cond_pos f v i y) (le_max_left 0 (-log (digitLaw p K y) - K * tritRate p)))
  rcases pos.eq_or_lt with zero | live
  · simp [← zero]
  cases i
  · simpa [excess] using cost
  simpa only [id_eq, ↓reduceIte, mul_add] using
    mul_le_mul_of_nonneg_left (s.output_cost f v marg live) pos

/-- Total positive excess of the window entropy over the reference
rate. The extra term is the information cost of revealing the past. -/
theorem conditional_excess (known : Knows past e)
    (z v : X → ZMod (3 ^ K)) (marg : ObservedEntropy.dist v s.p = digitLaw p K)
    (same : ∀ x y, past x = past y → (z x = z y ↔ v x = v y)) :
    ∃ E : ℝ, E ≤ excessMean p K + (s.after e z - s.after past v) ∧
      HasSum (fun i => s.weight e i *
        max 0 (FiniteEntropy.H (s.cond e z i) - K * tritRate p)) E := by
  -- The flag isolates histories whose conditional entropy exceeds the reference level.
  let flag (i : I) := decide (K * tritRate p < FiniteEntropy.H (s.cond e z i))
  refine ⟨s.after e (masked e flag z) - s.weight (flag ∘ e) true * (K * tritRate p), ?_, ?_⟩
  · have gain := s.mask_gain e past known flag z
    rw [s.after_eq past z v same] at gain
    linarith [s.masked_bound e past known flag z v marg same]
  apply ((s.masked_chain e flag z).sub ((s.flag_sum e flag).mul_right _)).congr_fun
  intro i
  by_cases h : K * tritRate p < FiniteEntropy.H (s.cond e z i)
  · simp [flag, h, max_eq_right (sub_nonneg.mpr h.le), mul_sub]
  simp [flag, h, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]

end Information.Sample
