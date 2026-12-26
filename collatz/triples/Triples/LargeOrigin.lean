module

public import Triples.OriginCost
public import Triples.Narrow
public import Triples.Origin.Part0
public import Triples.Origin.Part1
public import Triples.Origin.Part2
public import Triples.Origin.Part3
import Mathlib.Tactic.Linarith

/-!
# Large initial numerators (Section 8 and Appendix B)

Sum the strict negative potential up to the first small input.
The remaining approach to 2743 costs at worst 245 units of weight
and lasts at most 85 steps. The slope bound would force so many
large steps that even these losses and the entire potential range
cannot explain a competitive total.
-/

@[expose] public section
namespace Collatz.Triples.InversePath
open Grid
variable {x a s : ℕ → ℕ} {N H K : ℕ}

/-- Join the four contiguous certificate checks. Together they cover every odd
magnitude below the cutoff. -/
theorem origins_checked : OriginCertificate :=
  Grid.join (Grid.join quarter0 quarter1) (Grid.join quarter2 quarter3)

/-- The growth allowance for M steps still fits below the precision modulus. This lets
the graph bound apply at each intermediate magnitude. -/
theorem fits_width (h : InversePath x s a H N) {M : ℕ} (room : M < N)
    (big : 2^(2*M)*a 0 < 2^H) {t : ℕ} (le : t ≤ M) :
    height (a t) ≤ H := by
  have grow : a t ≤ 2^(2*t)*a 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have e := h.step t (by omega)
      have low := Nat.le_mul_of_pos_left (a (t+1))
        (by positivity : 0 < (2 : ℕ)^(s (t+1)-s t))
      rw [Nat.mul_succ,pow_add]
      linarith [ih (by omega)]
  have lt := grow.trans_lt ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by omega : 2*t ≤ 2*M))).trans_lt big)
  exact Nat.succ_le_of_lt ((pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
    ((Nat.log2_self_le (h.eligible t (by omega)).pos.ne').trans_lt lt))

/-- The last destination can be small. Its potential is nonnegative. -/
theorem first_crossing (h : InversePath x s a H N) {t : ℕ} (room : t < N)
    (large : ∀ i < t, 2^22 ≤ a i) (size : H ≤ K)
    (wide : ∀ i < t, height (a i) ≤ H) (pos : 0 < t) :
    4001*t ≤ 250000 + 3000*cost x K t := by
  let v := fun i => neg23.value neg23Data (a i)
  have edge : ∀ i < t, v i ≤ 250000 ∧ v (i+1)+4001 ≤ v i + 3000*copies (x i) K := by
    intro i hi
    have left := h.eligible i (by omega)
    have right := h.eligible (i+1) (by omega)
    have eq : neg23.Transition (a i) (a (i+1)) (s (i+1)-s i) := by
      change 3*(-(a i : ℤ))+23 = 2^(s (i+1)-s i)*(-(a (i+1) : ℤ))
      have e := h.step i (by omega)
      zify at e
      linarith
    have m := negative_word (q := 23) (h.obs i (by omega))
    obtain ⟨le,_,bound⟩ := edge_weight neg23Verified left.mask right.mask left.odd
      right.pos (large i hi) eq (wide i hi) m
    exact ⟨le,(bound rfl).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (copies_mono _ size)) _)⟩
  -- Keep both endpoint potentials in the induction. Every interior potential then
  -- cancels exactly, including on the last large-to-small edge.
  have sum : ∀ j ≤ t, v j+4001*j ≤ v 0+3000*cost x K j := by
    intro j hj
    induction j with
    | zero => simp [cost]
    | succ j ih =>
      rw [cost]
      linarith only [ih (by omega),(edge j hj).2]
  linarith only [sum t le_rfl,(edge 0 pos).1,Nat.zero_le (v t)]

/-- The large graph would force a surplus exceeding the allowance in the target, even
after paying for the endpoints. Hence the origin lies in the finite search range. -/
theorem necessary_small (h : InversePath x s a H N)
    (d : Diagram x s N) (start : s 0 = 0) (wide : 24 ≤ H) (size : H ≤ K)
    {M : ℕ} (room : M+85 < N) (phase : ∃ j, a M = magnitude j)
    (sl : ∀ t ≤ M+85, 2^(s t) ≤ 3^t) (big : 2^(2*(M+85))*a 0 < 2^H)
    (cheap : cost x K N ≤ target N) : a 0 < 2^22 := by
  classical
  by_contra! high
  have ex : ∃ j, a j < 2^22 := by
    obtain ⟨j,e⟩ := phase
    exact ⟨M,by rw [e]; have := (mag_facts j).2.1; omega⟩
  -- Stop at the first small magnitude. Minimality guarantees a large source on every
  -- edge up to and including the crossing.
  let t := Nat.find ex
  have low : a t < 2^22 := Nat.find_spec ex
  have early : t ≤ M := by
    obtain ⟨j,e⟩ := phase
    exact Nat.find_min' ex (by rw [e]; have := (mag_facts j).2.1; omega)
  have pos : 0 < t := by by_contra! e; rw [show t = 0 by omega] at low; omega
  have graph := h.first_crossing (t := t) (by omega)
    (fun i hi => le_of_not_gt (Nat.find_min ex hi)) size
    (fun i hi => h.fits_width room big (by omega)) pos
  -- The certificate at the crossing controls the intermediate cost up to a visit to
  -- 2743. From there the ordinary cycle estimate applies.
  obtain ⟨u,late,hu,endAt⟩ := h.visit (by omega) phase
  have mark := (h.classified origins_checked (early.trans late) hu endAt low).1
  obtain ⟨j,_,len,hit,weight⟩ := h.credit (by omega) size (by omega) mark
  -- The slope bound delays this visit when the initial magnitude is large. Thus
  -- enough graph surplus survives both the potential loss and the intermediate
  -- deficit.
  have delay := h.delay d start (by omega : j < N) (fun i hi => sl i (by omega))
  have rest := h.template_cost d wide size (by omega : j < N) negRow neg_checked
    (by rw [hit]; decide)
  have tail := (cycle_cost (N-j)).1
  have upper := (target_error N).2
  omega

end Collatz.Triples.InversePath
