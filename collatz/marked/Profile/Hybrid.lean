import Profile.Relative

/-!
# Two prefix distributions for a prescribed final total

The first measure starts with a uniform tree word at its own depth.
The second starts with independent bits. In each, weight a prefix by
the probability that *independent* remaining bits would complete it
to m. Only at t=k does the first measure give the actual conditional
tree law. At an earlier cut it need not be the law of a prefix drawn
from the final tree.

All weights below include the common divisor π_k(m), so the second
law is already normalized. For the first law the remaining denominator
is exactly the ratio controlled by interpolation.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open MathFind.Bridge Collatz.Profile.Finite

/-- Multiply a word test by the completion factor at its final count. -/
def mark (k m t : ℕ) (F : Word → ℝ) (u : Word) : ℝ := weight k m t (ones u) * F u

/-- The probability functional obtained from a base law P. The value
of z below is its integral of the weight, proved for each application. -/
def reweight (k m t : ℕ) (P : Form Word) (z : ℝ) : Form Word where
  toFun F := P (mark k m t F) / z
  map_add' F G := by
    have e : mark k m t (F+G) = mark k m t F + mark k m t G := by
      funext u; simp [mark,mul_add]
    rw [e,map_add,add_div]
  map_smul' a F := by
    have e : mark k m t (a • F) = a • mark k m t F := by
      funext u; simp [mark,mul_left_comm]
    rw [e,map_smul,smul_eq_mul,mul_div_assoc]
    rfl

/-- A nonnegative weight with positive average defines a probability
measure on the original finite sample space. -/
theorem reweight_law {t : ℕ} (k m : ℕ) {P : Form Word} (hp : Law (space t) P)
    {z : ℝ} (hz : 0 < z) (he : P (mark k m t 1) = z) :
    Law (space t) (reweight k m t P z) := by
  refine ⟨?_,?_⟩
  · intro F hF
    exact div_nonneg (hp.pos (mark k m t F)
      (fun u hu => mul_nonneg (weight_bounds _ _ _ _).1 (hF u hu))) hz.le
  · change P _ / z = _
    rw [he,div_self hz.ne']

/-- The measure on provisional legal prefixes. -/
def firstLaw (k m t : ℕ) (x : ℤ) := reweight k m t (tree t x) (ratio k m t x)

/-- The prefix of a uniform binary word of length k with m ones. -/
def secondLaw (k m t : ℕ) := reweight k m t (trials t) 1

/-- The new proposed tree word after d trial draws. The denominator
still belongs to the old cut. Only the weight sees the new cut. -/
def proposed (k m t d : ℕ) (x : ℤ) (F : Word → ℝ) :=
  tree t x (fresh d (mark k m (t+d) F)) / ratio k m t x

/-- A joint law at any cut. Its support is required to have the
correct word lengths independently of both marginal identities. -/
abbrev JointAt (k m t : ℕ) (x : ℤ) (J : Form Pair) :=
  Couples (space t) (space t) (firstLaw k m t x) (secondLaw k m t) J

variable {k m t d : ℕ} {c : ℝ} {x : ℤ}

/-- The factor left to divide out on the first side is the ratio
appearing in the prefix interpolation. -/
theorem ratio_eq (k m t : ℕ) (x : ℤ) : tree t x (mark k m t 1) = ratio k m t x := by
  have he : mark k m t 1 = fun u => weight k m t (ones u) := by funext u; simp [mark]
  rw [he]
  rfl

/-- Successive independent averages remove the later weight.
This is the law of total probability, expressed on a fixed prefix u. -/
theorem fresh_mass (ht : t+d ≤ k) (m : ℕ) :
    fresh d (mark k m (t+d) 1) = mark k m t 1 := by
  funext u
  simp only [fresh,mark,Pi.one_apply,mul_one,ones_append,weight,div_eq_inv_mul,avg_mul]
  rw [← smooth_avg,← smooth_add,show d+(k-(t+d))=k-t by omega]

/-- Every intermediate normalization is positive, from the empty
prefix to the final conditioning event. -/
theorem Safe.ratio_pos (w : Safe c k m) (ht : t ≤ k) (hx : ¬3 ∣ x) :
    0 < ratio k m t x := lt_of_lt_of_le (by norm_num) (w.lower t ht x hx)

/-- Both marginals are probability laws. The second normalization
uses only independent sampling, so it follows by returning to time 0. -/
theorem Safe.laws (w : Safe c k m) (ht : t ≤ k) (hx : ¬3 ∣ x) :
    Law (space t) (firstLaw k m t x) ∧ Law (space t) (secondLaw k m t) := by
  refine ⟨reweight_law k m (tree_law t x hx) (w.ratio_pos ht hx) (ratio_eq _ _ _ _),
    reweight_law k m (trials_law t) zero_lt_one ?_⟩
  have he := congrFun (fresh_mass (t:=0) (d:=t) (k:=k) (by omega) m) []
  rw [show mark k m t 1 = fun u => weight k m t (ones u) by funext u; simp [mark]]
  simpa [fresh,mark,ones,start (feasible w.horizon w.small),trials] using he

/-- A first joint law at the short initial segment. Independence here
does not impose any independence on the pair at later cuts. -/
theorem Safe.initial (w : Safe c k m) (ht : t ≤ k) (hx : ¬3 ∣ x) :
    JointAt k m t x (tensor (firstLaw k m t x) (secondLaw k m t)) := by
  obtain ⟨hp,hq⟩ := w.laws ht hx
  refine ⟨hp.pos.tensor hq.pos,?_,?_⟩
  · intro F
    rw [tensor_left,hq.unit,one_mul]
  · intro G
    rw [tensor_right,hp.unit,one_mul]

end Collatz.Profile.Given
