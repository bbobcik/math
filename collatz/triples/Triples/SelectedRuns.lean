module

public import Triples.Links
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Paying for the interval between two old runs (Section 5)

Select disjoint constant runs in the gap, in increasing order of bit
position. We will apply the estimate with every run of length at least
δh selected. The arithmetic proof works for any such selection. Bits
outside the selection are charged at their full number, including zeros.
-/

@[expose] public section
namespace Collatz.Triples

/-- Selection inside [b,L), relative to the low cut c. Each pair is the
start offset and length of a selected run. The next interval cannot start
below the end of the current one. -/
def Selected (x : ℤ) (c L : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | b, [] => b ≤ L
  | b, (v,g) :: rest => b ≤ v ∧ ConstantRun x (c+v) g ∧ Selected x c L (v+g) rest

/-- Total width occupied by the selected runs. -/
def occupied (runs : List (ℕ × ℕ)) : ℕ := (runs.map Prod.snd).sum

/-- Split a binary remainder into two adjacent intervals. Expressing both
parts as differences of quotients avoids any assumption on higher bits. -/
private theorem split_bits (x : ℤ) (c w m : ℕ) :
    upper x c % 2^(w+m) = upper x c % 2^w + 2^w * (upper x (c+w) % 2^m) := by
  have eq (b g : ℕ) : upper x b % 2^g = upper x b - 2^g * upper x (b+g) := by
    rw [upper_add]
    exact eq_sub_of_add_eq (Int.emod_add_mul_ediv _ _)
  rw [eq, eq, eq, pow_add, Nat.add_assoc]
  ring

/-- Split at every selected run. The target equality records all bits
of the interval at once, with offsets measured from c. -/
theorem Selected.pieces {x : ℤ} {c L b : ℕ} {runs : List (ℕ × ℕ)}
    (sel : Selected x c L b runs) :
    ∃ X, b + occupied runs + X = L ∧
      Pieces L b runs.length X (upper x (c+b) % 2^(L-b) * 2^b) := by
  have size (i w : ℕ) : |upper x i % 2^w| ≤ (2 : ℤ)^w := by
    rw [abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact (Int.emod_lt_of_pos _ (by positivity)).le
  induction runs generalizing b with
  | nil =>
    change b ≤ L at sel
    refine ⟨L-b, by simp [occupied]; omega, Pieces.last (by omega) (size _ _)⟩
  | cons p rest ih =>
    obtain ⟨v,g⟩ := p
    obtain ⟨le, run, next⟩ := sel
    obtain ⟨X, len, parts⟩ := ih next
    refine ⟨v-b+X, ?_, ?_⟩
    · simp [occupied] at len ⊢
      omega
    let u := decide (upper x (c+v+g-1) % 2 = 1)
    have digit : upper x (c+v) % 2^g = if u then 2^g-1 else 0 := by
      rw [run.2]
      simp only [u, decide_eq_true_eq]
      split
      · rename_i h; rw [h, mul_one]
      · rename_i h; rw [show upper x (c+v+g-1) % 2 = 0 by omega, mul_zero]
    have step := Pieces.next (b := b) (w := v-b) (g := g) u (size (c+b) (v-b))
      (show Pieces L (b+(v-b)+g) rest.length X _ by rwa [Nat.add_sub_of_le le])
    rw [Nat.add_sub_of_le le] at step
    rw [show L-b = v-b + (g + (L-(v+g))) by omega, split_bits,
      show c+b+(v-b) = c+v by omega, split_bits x (c+v) g, digit,
      show c+v+g = c+(v+g) by omega]
    convert step using 1
    rw [pow_add (2 : ℤ) v g, show (2 : ℤ)^v = 2^(v-b) * 2^b by rw [← pow_add, Nat.sub_add_cancel le]]
    split <;> ring

/-- A direct form of the interval estimate on actual digit runs. The
conclusion charges exactly the bits outside the chosen runs. At the top
of a finite word the upper coefficient may be zero. -/
theorem selected_age {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (x : ℕ → ℤ) (t c L g j : ℕ) (runs : List (ℕ × ℕ)),
      Age x c t j → h ≤ j → (3 : ℤ)^h ∣ rounded (x t) (c+L+g) →
      ConstantRun (x t) (c+L) g → Selected (x t) c L 0 runs →
      (∀ r ∈ runs, δ * h ≤ (r.2 : ℝ)) →
      (h : ℝ) ≤ ((L - occupied runs : ℕ) : ℝ) + ε * L := by
  obtain ⟨H, gap⟩ := old_run_gap he hd
  refine ⟨H, ?_⟩
  intro h hh x t c L g j runs a aj dv run sel large
  obtain ⟨X, len, parts⟩ := sel.pieces
  simp only [Nat.zero_add, Nat.add_zero, Nat.sub_zero, pow_zero, mul_one] at len parts
  have space : (runs.length : ℝ) * (δ * h) ≤ occupied runs := by
    clear sel len parts
    induction runs with
    | nil => simp [occupied]
    | cons r rs ih =>
      have first := large r (by simp)
      have rest := ih (fun s hs => large s (by simp [hs]))
      simp only [occupied, List.length_cons, List.map_cons, List.sum_cons,
        Nat.cast_add, Nat.cast_one] at rest ⊢
      linarith
  rw [show L - occupied runs = X by omega]
  exact gap h hh (x t) c L g runs.length X a.divides.1 run
    (dvd_trans (pow_dvd_pow _ aj) a.divides.2) dv
    parts (space.trans (by exact_mod_cast (show occupied runs ≤ L by omega)))

end Collatz.Triples
