module

public import Triples.Blocks
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An interval between old runs (Section 5)

Read the bits from low to high. Cut immediately before and after each
long run. The intervening pieces of arbitrary digits are allowed to be
empty. There is one more such piece than there are long runs.

The two rounding bits outside the interval have opposite signs. They
are included as separate terms, even when the intervening width is zero.
-/

@[expose] public section
namespace Collatz.Triples

/-- A decomposition of the bits in [b,L). The first index counts long
runs, the second counts all intervening bits, and the final argument is
the integer represented by the interval in its original positions. -/
inductive Pieces (L : ℕ) : ℕ → ℕ → ℕ → ℤ → Prop where
  /-- All remaining bits form one unrestricted piece. -/
  | last {b w : ℕ} {a : ℤ} (endAt : b+w = L) (size : |a| ≤ 2^w) :
      Pieces L b 0 w (a * 2^b)
  /-- First w unrestricted bits, then g equal bits and the remaining pieces. -/
  | next {b w g n X : ℕ} {a r : ℤ} (u : Bool) (size : |a| ≤ 2^w)
      (rest : Pieces L (b+w+g) n X r) :
      Pieces L b (n+1) (w+X)
        (a * 2^b + (if u then (2^g-1)*2^(b+w) else 0) + r)

/-- The offset of a piece cannot exceed the right boundary. -/
theorem Pieces.fits {L b n X : ℕ} {r : ℤ} (p : Pieces L b n X r) : b ≤ L := by
  induction p with
  | last => omega
  | next => omega

/-- One coefficient for each unrestricted piece and at most two signed
units for each long run. A zero run needs no actual summands. -/
theorem Pieces.blocks {L b n X : ℕ} {r : ℤ} (p : Pieces L b n X r) :
    Blocks (3*n+1) L X r := by
  induction p with
  | last e size => exact Blocks.single size e.le
  | @next b w g n X a r u size rest ih =>
    have fits := rest.fits
    have low := Blocks.single (L := L) (v := b) size (by omega)
    have run : Blocks 2 L 0 (if u then (2^g-1)*2^(b+w) else 0) := by
      cases u
      · exact Blocks.zero _ _ _
      · exact Blocks.ones fits
    rw [show 3*(n+1)+1 = (1+2)+(3*n+1) by omega]
    exact (low.add run).add ih

/-- Add both endpoint corrections in r + u − 2^L v. The exponent budget
for the coefficients stays X because a nonzero endpoint is a unit. -/
theorem Pieces.rounded {L n X : ℕ} {r : ℤ} (p : Pieces L 0 n X r)
    {u v : ℤ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Blocks (3*n+3) L X (r + u - 2^L * v) := by
  have low := Blocks.single (L := L) (v := 0) (w := 0) (a := u) (by simpa) (by omega)
  have high := Blocks.single (L := L) (v := L) (w := 0) (a := -v) (by simpa) (by omega)
  rw [show r + u - 2^L * v = r + u * 2^0 + -v * 2^L by ring]
  exact (p.blocks.add low).add high

/-- For old runs separated by L bits, either εL already pays for the
age, or only boundedly many long runs fit. The parameter δ is fixed
before choosing the threshold H. The last hypothesis expresses the
disjointness of n long runs, each of length at least δh. -/
theorem interval_age {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (L n X : ℕ) (r u v : ℤ),
      Pieces L 0 n X r → |u| ≤ 1 → |v| ≤ 1 →
      r + u - 2^L * v ≠ 0 → (3 : ℤ)^h ∣ r + u - 2^L * v →
      (n : ℝ) * (δ * h) ≤ L → (h : ℝ) ≤ X + ε * L := by
  obtain ⟨D, large⟩ := exists_nat_gt (1 / (ε * δ))
  obtain ⟨H, useBound⟩ := blocks_age he (3*D+3)
  refine ⟨H, ?_⟩
  intro h hh L n X r u v pieces hu hv hn dv space
  by_cases easy : (h : ℝ) ≤ ε * L
  · exact easy.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have small : (n : ℝ) * (ε * δ) < 1 := by
    have cmp : (n : ℝ) * (ε * δ) * h < 1 * h := by
      rw [one_mul, show (n : ℝ) * (ε * δ) * h = ε * (n * (δ * h)) by ring]
      exact (mul_le_mul_of_nonneg_left space he.le).trans_lt (lt_of_not_ge easy)
    exact lt_of_mul_lt_mul_right cmp (Nat.cast_nonneg _)
  have nd : n ≤ D := by
    exact_mod_cast ((lt_div_iff₀ (mul_pos he hd)).mpr small).le.trans large.le
  obtain ⟨ps, len, data⟩ := pieces.rounded hu hv
  exact useBound h hh L X _ ⟨ps, by omega, data⟩ hn dv

end Collatz.Triples
