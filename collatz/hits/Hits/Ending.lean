module

public import Hits.Count
import Mathlib.Tactic.Ring

/-! # A short certificate for the final thirty inputs

The last measured input is known to h bits. Inverting a gap of
g determines h+g bits, so the earlier rows already constrain the
unseen high digits. We stop at 30 bits once the future is fixed.
-/

@[expose] public section
namespace Collatz.Hits

def prior (p : ℕ) := if p = 0 then 0 else if p = 1 then 3 else p-1
def gapOf (p : ℕ) := if p = 1 then 1 else 2

/-- Only phase 3 may contain a triple in this interval. -/
def Clean (p x : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => (p = 3 ∨ indicator x 49 = 0) ∧
    ∃ y, 3*y+1 = 2^gapOf (prior p)*x ∧ Clean (prior p) y n

def backWord (x g h : ℕ) :=
  ((x*2^g+2^h-1)*187649984473771) % 2^h

private def possible (p x h : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let q := prior p
    let g := gapOf q
    let k := min 49 (h+g)
    (decide (p = 3) || decide (mask x h = 0)) && possible q (backWord x g k) k n

def terminal (p r : ℕ) : Bool :=
  if p = 0 then [1,16777217,8388609,25165825,4194305,12582913,18874369,9437185].contains r
  else if p = 1 then r == 6710891 else r == 26843553

private def tree (p r h : ℕ) : ℕ → Bool
  | 0 => terminal p (r%2^25)
  | n+1 =>
    let test := fun y => !possible p y (h+1) 30 || tree p y (h+1) n
    test r && test (r+2^h)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem checked : tree 0 1 6 24 = true ∧ tree 1 43 6 24 = true ∧
    tree 2 33 6 24 = true := by decide +kernel

theorem visible {x h : ℕ} (le : h ≤ 49) (clear : indicator x 49 = 0) :
    mask (x%2^h) h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ne : (mask (x%2^h) h).testBit i ≠ true := by
    intro w
    obtain ⟨len,found⟩ := (bit _ _ _).mp w
    apply (miss_iff x 49).mp clear i (by omega)
    simp only [Triples.hit, Nat.testBit_mod_two_pow,Bool.and_eq_true] at found ⊢
    exact ⟨⟨found.1.1.2,found.1.2.2⟩,found.2.2⟩
  simp [Bool.eq_false_iff.mpr ne]

/-- The multiplier is the inverse of three modulo 2^49. The
subtraction is performed after adding the modulus, including at zero. -/
theorem inverse {x y g : ℕ} (eq : 3*y+1 = 2^g*x) (h : ℕ) :
    let k := min 49 (h+g)
    backWord (x%2^h) g k = y%2^k := by
  let k := min 49 (h+g)
  have old : x%2^h ≡ x [MOD 2^h] := Nat.mod_mod _ _
  have ext := old.mul_right' (2^g)
  rw [← pow_add,mul_comm x,← eq] at ext
  have plus : (x%2^h)*2^g+2^k ≡ 3*y+1 [MOD 2^k] := by
    have e : (x%2^h)*2^g+2^k ≡ (x%2^h)*2^g [MOD 2^k] := Nat.add_mod_right _ _
    exact e.trans (ext.of_dvd (pow_dvd_pow _ (min_le_right _ _)))
  have rem := Nat.ModEq.sub (by have := Nat.two_pow_pos k; omega :
    1 ≤ (x%2^h)*2^g+2^k) (by omega : 1 ≤ 3*y+1) plus (Nat.ModEq.refl 1)
  rw [Nat.add_sub_cancel] at rem
  have one : 3*187649984473771 ≡ 1 [MOD 2^k] :=
    Nat.ModEq.of_dvd (pow_dvd_pow _ (min_le_left _ _))
      (by decide +kernel : 3*187649984473771 ≡ 1 [MOD 2^49])
  have final := rem.mul_right 187649984473771
  rw [show 3*y*187649984473771 = 3*187649984473771*y by ring] at final
  exact final.trans (by simpa only [one_mul] using one.mul_right y)

private theorem possible_of_clean {p x n : ℕ} (c : Clean p x n)
    (h : ℕ) (le : h ≤ 49) : possible p (x%2^h) h n = true := by
  induction n generalizing p x h with
  | zero => rfl
  | succ n ih =>
    rw [Clean] at c
    obtain ⟨v,y,eq,rest⟩ := c
    rw [possible]
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨v.imp_right (visible le),by rw [inverse eq h]; exact ih rest _ (min_le_left _ _)⟩

private theorem covers {p x : ℕ} (c : Clean p x 30)
    (h n : ℕ) (len : h+n = 30) (test : tree p (x%2^h) h n = true) :
    terminal p (x%2^25) = true := by
  induction n generalizing h with
  | zero =>
    rw [tree,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : 25 ≤ h))] at test
    exact test
  | succ n ih =>
    apply ih (h+1) (by omega)
    have ok := possible_of_clean c (h+1) (by omega)
    have bits : x%2^(h+1) = x%2^h ∨ x%2^(h+1) = x%2^h+2^h := by
      rw [pow_succ,Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one (x/2^h) with a|a <;> simp [a]
    rw [tree] at test
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    rcases bits with e|e
    · rw [e] at ok ⊢
      simpa only [ok,Bool.not_true,Bool.false_or] using a
    · rw [e] at ok ⊢
      simpa only [ok,Bool.not_true,Bool.false_or] using b

theorem terminal_of_clean {p x : ℕ} (c : Clean p x 30)
    (phase : p = 0 ∧ x%64 = 1 ∨ p = 1 ∧ x%64 = 43 ∨ p = 2 ∧ x%64 = 33) :
    terminal p (x%2^25) = true := by
  apply covers c 6 24 rfl
  change tree p (x%64) 6 24 = true
  rcases phase with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;> rw [e]
  · exact checked.1
  · exact checked.2.1
  exact checked.2.2

end Collatz.Hits
