module

public import Interchange.Scale

/-! Probability estimates before imposing the new tests. The
collection of trials used at a boundary may depend on all preceding
bits. Each estimate is uniform over this past. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def tiny (R : ℕ) (w : Word) :=
  ∃ i ∈ List.range (2^R), w = InverseTree.forwardBits (span R) (i+1)

/-- An event of mass at most 2^(−m), written without division. -/
def rare (m : ℕ) (P : ℝ) := 2^m*P ≤ 1

theorem rare.less {m n : ℕ} {a : ℝ} (h : rare m a) (pos : 0 ≤ a) (le : n ≤ m) :
    rare n a := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      le) pos).trans h

theorem rare.cover {α : Type} (D : Law) (l : List α) (P : α → Word → Prop)
    {r t s : ℕ} (size : l.length ≤ 2^r) (le : s+r ≤ t)
    (h : ∀ i ∈ l, rare t (D.prob (P i))) :
    rare s (D.prob fun w => ∃ i ∈ l, P i w) := by
  have b : ∀ i ∈ l, D.prob (P i) ≤ 1/(2:ℝ)^t := by
    intro i hi
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h i hi
  unfold rare
  apply (mul_le_mul_of_nonneg_left (D.cover l P b) (by positivity : 0 ≤ (2:ℝ)^s)).trans
  rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  have z : (l.length : ℝ) ≤ 2^r := by exact_mod_cast size
  apply (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (2:ℝ)^s)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) le

namespace Scale
variable {R : ℕ} {d : ℝ} {next : Word → Law} (s : Scale R d next)
include s

theorem enough (P : ℝ) (pos : 0 ≤ P) (h : rare R P) : P ≤ d/30 := by
  have large := scale_poly s.size (j := 1) (by decide)
  rw [pow_one] at large
  have m : 12*R ≤ 2^R := (Nat.mul_le_mul_right _ (by decide : 12 ≤ 2^64)).trans large
  have k : 12*(R:ℝ) ≤ 2^R := by exact_mod_cast m
  have e := (mul_le_mul_of_nonneg_right k pos).trans h
  have size := s.size
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by exact_mod_cast (show 0 < R by omega))
  linarith only [e,s.gain]

theorem tiny_prob (x : Word) :
    (Law.chain next x (blocks R)).prob (tiny R) ≤ d/30 := by
  apply s.enough _ (Law.range ..).1
  apply rare.cover _ (List.range (2^R))
    (fun i w => w = InverseTree.forwardBits (span R) (i+1))
    (r := R) (t := 2*R) (by simp) (by omega)
  intro i _
  have small := s.small
  have pos := s.pos
  have mass := Law.atom s.law (by linarith) x (blocks R)
    (InverseTree.forwardBits (span R) (i+1))
  have hs : 8*(2*R) ≤ blocks R := by
    unfold blocks groups
    have := s.size
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have a : 0 ≤ 1-(1/5+d) := by linarith
  apply (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ (2:ℝ)^(2*R))).trans
  have b := pow_le_pow_of_le_one a (by linarith) hs
  rw [pow_mul] at b
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2:ℝ)^(2*R))).trans
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (half_power (by linarith) (by linarith) (by norm_num; linarith))

theorem survival (x : Word) {t : Trial} {b : ℤ} (lo : b-↑(130*R:ℕ) ≤ t.k) :
    rare (301*R) ((Law.chain next x (blocks R)).prob (survives b (R*8) t)) := by
  have size := s.size
  have small := s.small
  have pos := s.pos
  have le : (1/5+d)*d ≤ 1 := by nlinarith
  have q := Law.survival_prob s.law (by omega) pos.le (by linarith) le x (groups R) t b
  let P := (Law.chain next x (blocks R)).prob (survives b (R*8) t)
  have cond : (2:ℝ)^(R^3)*(stake b*P) ≤ (2:ℝ)^(130*R)*stake b := by
    apply (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (2:ℝ)^(R^3))).trans
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (stake_pos _).le s.contraction).trans (stake_above lo)
  have ord : 301*R+130*R ≤ R^3 := by
    rw [show R^3 = R^2*R by ring,← Nat.add_mul]
    exact Nat.mul_le_mul_right _
      (le_trans (by omega : 301+130 ≤ R) (Nat.le_self_pow (by decide) _))
  have smallP : 0 ≤ P := (Law.range ..).1
  have u := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ord) (mul_nonneg (stake_pos b).le smallP)).trans cond
  rw [pow_add] at u
  change (2:ℝ)^(301*R)*P ≤ 1
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity : 0 < (2:ℝ)^(130*R)) (stake_pos b))
  linarith only [u]

theorem boundary (x : Word) (n : ℕ) {t : Trial} {a : ℤ} (lo : a+2*↑(63*R:ℕ) ≤ t.k) :
    rare (63*R) ((Law.chain next x n).prob (fun w => (t.advance w).k < a)) := by
  have q := Law.low_prob s.law s.pos.le x n t a
  apply le_of_mul_le_mul_left _ (stake_pos a)
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left q (by positivity)).trans (stake_below lo)

end Scale
end Collatz.Interchange
