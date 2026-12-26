module

public import Triples.AgeBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed blocks between two surviving runs (Section 5)

We represent a nonzero summand by its signed coefficient and its offset.
Repeated offsets and cancellation are allowed. A whole block of ones
is a difference of two shifted units. A mixed block uses its actual
value as coefficient and costs at most its width in the exponent.
-/

@[expose] public section
namespace Collatz.Triples

/-- Each pair (a,v) stands for the integer a · 2^v. -/
def term (p : ℤ × ℕ) : ℤ := p.1 * 2 ^ p.2

/-- A representation with at most d summands, each fitting in scale
2^L and with product of coefficient sizes at most 2^X. -/
def Blocks (d L X : ℕ) (z : ℤ) : Prop :=
  ∃ ps : List (ℤ × ℕ), ps.length ≤ d ∧ (ps.map term).sum = z ∧
    (∀ p ∈ ps, term p ≠ 0 ∧ |term p| ≤ (2 : ℤ)^L) ∧
    (ps.map (fun p => |p.1|)).prod ≤ (2 : ℤ)^X

/-- No terms are needed for zero. This also covers a missing boundary bit. -/
theorem Blocks.zero (d L X : ℕ) : Blocks d L X 0 := by
  refine ⟨[], by simp, by simp, by simp, ?_⟩
  simpa using (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := X))

/-- A block of width w starting at position v fits if v+w ≤ L.
Exclude zero coefficients from the list even when the block is empty. -/
theorem Blocks.single {a : ℤ} {v w L : ℕ} (size : |a| ≤ (2 : ℤ)^w)
    (fits : v + w ≤ L) : Blocks 1 L w (a * 2 ^ v) := by
  by_cases ha : a = 0
  · rw [ha, zero_mul]
    exact Blocks.zero _ _ _
  refine ⟨[(a, v)], by simp, by simp [term], ?_, by simpa using size⟩
  simp only [List.mem_singleton, forall_eq, term]
  refine ⟨mul_ne_zero ha (by positivity), ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ v)]
  calc
    _ ≤ 2 ^ w * 2 ^ v := mul_le_mul_of_nonneg_right size (by positivity)
    _ = 2 ^ (v+w) := by rw [pow_add, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by decide) fits

/-- Concatenation adds the budgets. Taking the sum before cancelling
keeps the operation valid at the two shared boundaries of a run. -/
theorem Blocks.add {d e L X Y : ℕ} {a b : ℤ} (ha : Blocks d L X a)
    (hb : Blocks e L Y b) : Blocks (d+e) L (X+Y) (a+b) := by
  obtain ⟨p,hp,rfl,sp,cp⟩ := ha
  obtain ⟨q,hq,rfl,sq,cq⟩ := hb
  refine ⟨p ++ q, by simpa using Nat.add_le_add hp hq, by simp, ?_, ?_⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (sp r) (sq r)
  · rw [List.map_append, List.prod_append, pow_add]
    exact mul_le_mul cp cq (List.prod_nonneg (by simp only [List.mem_map]; rintro _ ⟨p, _, rfl⟩; exact abs_nonneg _)) (by positivity)

/-- A run of ones costs two terms regardless of its width, with coefficient
product one. This includes the case of two opposite terms at the same offset. -/
theorem Blocks.ones {v w L : ℕ} (fits : v + w ≤ L) :
    Blocks 2 L 0 ((2 ^ w - 1) * 2 ^ v) := by
  have high := Blocks.single (a := 1) (w := 0) (v := v+w) (by simp) fits
  have low := Blocks.single (a := -1) (w := 0) (v := v) (L := L) (by simp) (by omega)
  rw [show ((2 : ℤ)^w - 1) * 2^v = 1 * 2^(v+w) + -1 * 2^v by rw [pow_add]; ring]
  exact high.add low

/-- Reindex the list by its positions. In particular equal terms still
contribute separately to the coefficient product. -/
theorem blocks_age {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (L X : ℕ) (z : ℤ), Blocks D L X z → z ≠ 0 →
      (3 : ℤ)^h ∣ z → (h : ℝ) ≤ X + ε * L := by
  obtain ⟨H, all⟩ := uniform_age_estimate hε D
  refine ⟨H, ?_⟩
  rintro h hh L X z ⟨p,hlen,rfl,ok,prod⟩ hn hd
  cases p with
  | nil => simp at hn
  | cons b bs =>
    let ps := b :: bs
    have eq : ∑ i : Fin (bs.length+1), term (ps.get i) = (ps.map term).sum := by
      rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
    have coeff : ∏ i : Fin (bs.length+1), |(ps.get i).1| =
        (ps.map (fun p => |p.1|)).prod := by
      rw [← List.prod_ofFn]
      change (List.ofFn ((fun p : ℤ × ℕ => |p.1|) ∘ ps.get)).prod = _
      rw [← List.map_ofFn, List.ofFn_get]
    apply all bs.length (by simp at hlen; omega) h L X hh
      (fun i => (ps.get i).1) (fun i => (ps.get i).2)
    · exact fun i => (ok _ (ps.get_mem i)).1
    · exact eq.symm ▸ hn
    · exact eq.symm ▸ hd
    · exact_mod_cast coeff.le.trans prod
    · intro i
      exact_mod_cast (ok _ (ps.get_mem i)).2

end Collatz.Triples
