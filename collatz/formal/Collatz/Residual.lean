module

public import Collatz.WordDistribution
public import Collatz.ObservedEntropy
public import Collatz.MixtureEntropy
public import Collatz.EntropyCompact
public import Collatz.GapBias
public import Collatz.BlockRates
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Entropy remaining after observing the root

Conditional block entropy for the inverse-gap process. The initial
n trits are a deterministic function of the n gaps. Their entropy can
therefore be subtracted from the joint word entropy without constructing
a conditional distribution on infinite sequences.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real Collatz.GapBias

/-- The residue of F / 2^S, with F the integer numerator bias.
The bias routine expects the most recently applied gap first. -/
def digits (n : ℕ) (w : Word n) : ZMod (3 ^ n) :=
  let xs := (Word.list n w).reverse
  (bias xs : ZMod (3 ^ n)) * (2 ^ cost xs : ZMod (3 ^ n))⁻¹

/-- Probability of the low n trits under the cylinder law. -/
def digitLaw (p : Law) (n : ℕ) :=
  ObservedEntropy.dist (digits n) (fun w => p (Word.list n w))

/-- The residual uncertainty in n gaps given n trits, in nats. -/
def residual (p : Law) (n : ℕ) :=
  Word.joint p n - FiniteEntropy.H (digitLaw p n)

/-- Revealing the digits cannot remove more information than the word contains. -/
theorem residual_nonneg (p : Law) (h : p ∈ domain) (n : ℕ) : 0 ≤ residual p n :=
  sub_nonneg.mpr (ObservedEntropy.le_input (digits n)
    (Word.total (stationary h) n).summable (fun _ => ((stationary h).2.1 _).1)
    (Word.summable_entropy h n))

/-- The uncertainty left after observing digits is bounded by the original word entropy. -/
theorem residual_le (p : Law) (h : p ∈ domain) (n : ℕ) :
    residual p n ≤ Word.joint p n := by
  apply sub_le_self
  apply Finset.sum_nonneg
  intro y _
  have a := ObservedEntropy.probability (digits n) (Word.total (stationary h) n)
    (fun _ => ((stationary h).2.1 _).1) y
  exact negMulLog_nonneg a.1 a.2

/-- At one gap, the tail tuple is empty, with just one possible value. -/
theorem residual_first (p : Law) (h : p ∈ domain) : residual p 1 ≤ entropy p := by
  apply (residual_le p h 1).trans_eq
  have ok : Summable (fun w : ℕ × Unit => negMulLog (p [w.1])) := Word.summable_entropy h 1
  change (∑' w : ℕ × Unit, negMulLog (p [w.1])) = entropy p
  rw [ok.tsum_prod]
  simp [entropy]

/-- At each fixed width, the distribution of low trits varies
continuously on stationary laws. No moment bound on the limit is assumed. -/
theorem digits_limit {f : ℕ → Law} {p : Law} (hf : ∀ i, Stationary (f i))
    (h : Stationary p) (lim : Tendsto f atTop (𝓝 p)) (n : ℕ) :
    Tendsto (fun i => digitLaw (f i) n) atTop (𝓝 (digitLaw p n)) := by
  apply tendsto_pi_nhds.mpr
  intro y
  exact ObservedEntropy.dist_limit (digits n) (f := fun i w => f i (Word.list n w))
    (fun i _ => ((hf i).2.1 _).1) (fun i => Word.total (hf i) n)
    (Word.total h n) (fun w => tendsto_pi_nhds.mp lim (Word.list n w)) y

/-- The full word alphabet is countable. Its entropy needs the uniform
mean bound, unlike the finite output entropy. -/
theorem residual_continuous (A : ℝ) (f : ℕ → Law) (p : Law) (hf : ∀ i, Bounded A (f i))
    (lim : Tendsto f atTop (𝓝 p)) (n : ℕ) :
    Tendsto (fun i => residual (f i) n) atTop (𝓝 (residual p n)) := by
  have h : Bounded A p := (compact A).isClosed.mem_of_tendsto lim (Eventually.of_forall hf)
  exact (Word.joint_limit hf lim n).sub (FiniteEntropy.continuous_H.continuousAt.tendsto.comp
    (digits_limit (fun i => (hf i).1) h.1 lim n))

-- A one-tick inverse gap starts at residue 2 modulo three.
-- With a single preceding double the required residue is 1 instead.
example : digits 1 (0, ()) = 2 := by decide +kernel
example : digits 1 (1, ()) = 1 := by decide +kernel

/-- The mixture label can change either entropy by at most its own
entropy. Taking their difference gives the same absolute error bound. -/
theorem residual_mix (x : Law) (hx : x ∈ domain) (y : Law) (hy : y ∈ domain)
    (z : Law) (hz : z ∈ domain) (t : ℝ) (a : 0 < t) (b : t < 1)
    (mix : ∀ w, x w = t * y w + (1 - t) * z w) :
    ∃ C : ℝ, ∀ n, |residual x n - (t * residual y n + (1 - t) * residual z n)| ≤ C := by
  refine ⟨negMulLog t + negMulLog (1 - t), ?_⟩
  intro n
  let m (p : Law) (w : Word n) := p (Word.list n w)
  have mass (p : Law) (hp : p ∈ domain) : HasSum (m p) 1 := Word.total (stationary hp) n
  have pos (p : Law) (hp : p ∈ domain) (w : Word n) : 0 ≤ m p w :=
    ((stationary hp).2.1 _).1
  have H (p : Law) (hp : p ∈ domain) :
      HasSum (fun w => negMulLog (m p w)) (Word.joint p n) :=
    (Word.summable_entropy hp n).hasSum
  have eq (w : Word n) : m x w = t * m y w + (1 - t) * m z w := mix _
  obtain ⟨u, v⟩ := ObservedEntropy.mix_bounds a b (pos y hy) (pos z hz)
    (mass y hy) (mass z hz) (H x hx) (H y hy) (H z hz) eq
  have D (p : Law) : HasSum (fun i => negMulLog (digitLaw p n i))
      (FiniteEntropy.H (digitLaw p n)) := hasSum_fintype _
  have ok (p : Law) (hp : p ∈ domain) (i : ZMod (3 ^ n)) : 0 ≤ digitLaw p n i :=
    (ObservedEntropy.probability (digits n) (mass p hp) (pos p hp) i).1
  obtain ⟨r, s⟩ := ObservedEntropy.mix_bounds a b (ok y hy) (ok z hz)
    (ObservedEntropy.total_dist (digits n) (mass y hy))
    (ObservedEntropy.total_dist (digits n) (mass z hz)) (D x) (D y) (D z)
    (ObservedEntropy.mix_dist (digits n) (mass y hy).summable (mass z hz).summable eq)
  unfold residual
  rw [abs_le]
  constructor <;> linarith

/-- Only the split inequality remains in the abstract block contract. -/
theorem residual_blocks (sub : ∀ p ∈ domain, Subadditive (residual p)) : Blocks residual :=
  ⟨residual_nonneg, sub, residual_first, residual_continuous, residual_mix⟩

end StationaryWords
