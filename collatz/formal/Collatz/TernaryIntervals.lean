module

public import Collatz.TernaryMass
import Mathlib.Tactic.Linarith

/-! Partition [0,1) by consecutive half-open intervals in ternary digit
order. Zero-mass children give empty intervals. The selected interval at
each precision determines the next compatible ternary representative. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree.TernaryMass

/-- The left endpoint of a cylinder, with children ordered by next trit. -/
def left (W : TernaryMass) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, z =>
    let p := z % 3^n
    let d := z / 3^n
    W.left n p + (if d = 0 then 0 else W.mass (n+1) p) +
      (if d ≤ 1 then 0 else W.mass (n+1) (p+3^n))

/-- Every representative is one of its parent's three lifts. -/
private theorem lifts (n z : ℕ) (hz : z < 3^(n+1)) :
    ∃ p d : ℕ, p < 3^n ∧ d < 3 ∧ z = p+d*3^n := by
  let P := 3^n
  have pp : 0 < P := by dsimp [P]; positivity
  refine ⟨z%P,z/P,Nat.mod_lt _ pp,?_,?_⟩
  · apply (Nat.div_lt_iff_lt_mul pp).2
    simpa [P, pow_succ, Nat.mul_comm] using hz
  · exact (Nat.mod_add_div' _ _).symm

/-- Values of the endpoint formula at the three valid lifts. -/
private theorem left_lift (W : TernaryMass) (n p d : ℕ) (hp : p < 3^n)
    (_hd : d < 3) :
    W.left (n+1) (p+d*3^n) = W.left n p +
      (if d = 0 then 0 else W.mass (n+1) p) +
      (if d ≤ 1 then 0 else W.mass (n+1) (p+3^n)) := by
  have pos : 0 < 3^n := by positivity
  have mod : (p+d*3^n)%3^n = p := by simp [Nat.mod_eq_of_lt hp]
  have div : (p+d*3^n)/3^n = d := by
    rw [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hp, Nat.zero_add]
  simp only [left, mod, div]

/-- The three child intervals are consecutive and cover their parent. -/
private theorem children (W : TernaryMass) (n p : ℕ) (hp : p < 3^n) (t : ℝ) :
    (t ∈ Set.Ico (W.left n p) (W.left n p + W.mass n p)) ↔
    ∃ d : ℕ, d < 3 ∧
      t ∈ Set.Ico (W.left (n+1) (p+d*3^n))
        (W.left (n+1) (p+d*3^n) + W.mass (n+1) (p+d*3^n)) := by
  have powpos : 0 < 3^n := by positivity
  have h0 : p < 3^(n+1) := by rw [pow_succ]; omega
  have h1 : p+3^n < 3^(n+1) := by rw [pow_succ]; omega
  have h2 : p+2*3^n < 3^(n+1) := by rw [pow_succ]; omega
  have m0 := W.nonneg (n+1) p h0
  have m1 := W.nonneg (n+1) (p+3^n) h1
  have m2 := W.nonneg (n+1) (p+2*3^n) h2
  have split := W.split n p hp
  have L0 : W.left (n+1) p = W.left n p := by
    simpa using left_lift W n p 0 hp (by omega)
  have L1 : W.left (n+1) (p+3^n) = W.left n p + W.mass (n+1) p := by
    simpa using left_lift W n p 1 hp (by omega)
  have L2 : W.left (n+1) (p+2*3^n) =
      W.left n p + W.mass (n+1) p + W.mass (n+1) (p+3^n) := by
    simpa using left_lift W n p 2 hp (by omega)
  simp only [Set.mem_Ico]
  constructor
  · rintro ⟨lo,hi⟩
    by_cases h : t < W.left n p + W.mass (n+1) p
    · refine ⟨0, by omega, ?_⟩
      simpa [L0] using And.intro lo h
    · by_cases j : t < W.left n p + W.mass (n+1) p + W.mass (n+1) (p+3^n)
      · refine ⟨1, by omega, ?_⟩
        simp only [one_mul, L1]
        exact ⟨by linarith, j⟩
      · refine ⟨2, by omega, ?_⟩
        simp only [L2]
        exact ⟨by linarith, by linarith⟩
  · rintro ⟨d,hd,lo,hi⟩
    have cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · simp only [zero_mul, Nat.add_zero, L0] at lo hi
      constructor <;> linarith
    · simp only [one_mul, L1] at lo hi
      constructor <;> linarith
    · simp only [L2] at lo hi
      constructor <;> linarith

/-- A child interval is contained in its parent's interval. -/
private theorem child_subset (W : TernaryMass) (n z : ℕ) (hz : z < 3^(n+1)) :
    Set.Ico (W.left (n+1) z) (W.left (n+1) z + W.mass (n+1) z) ⊆
      Set.Ico (W.left n (z%3^n)) (W.left n (z%3^n) + W.mass n (z%3^n)) := by
  obtain ⟨p,d,hp,hd,rfl⟩ := lifts n z hz
  have mod : (p+d*3^n)%3^n = p := by simp [Nat.mod_eq_of_lt hp]
  rw [mod]
  intro t ht
  exact (children W n p hp t).2 ⟨d,hd,ht⟩

/-- Every valid interval stays in the root interval [0,1). -/
theorem interval_subset (W : TernaryMass) (n z : ℕ) (hz : z < 3^n) :
    Set.Ico (W.left n z) (W.left n z + W.mass n z) ⊆ Set.Ico (0:ℝ) 1 := by
  induction n generalizing z with
  | zero =>
    have : z = 0 := by simp at hz; omega
    subst z
    simp [left, W.start]
  | succ n ih =>
    exact (child_subset W n z hz).trans (ih _ (Nat.mod_lt _ (by positivity)))

/-- Two distinct children of one node have disjoint half-open interiors. -/
private theorem children_unique (W : TernaryMass) (n p d e : ℕ)
    (hp : p < 3^n) (hd : d < 3) (he : e < 3) (t : ℝ)
    (a : t ∈ Set.Ico (W.left (n+1) (p+d*3^n))
      (W.left (n+1) (p+d*3^n) + W.mass (n+1) (p+d*3^n)))
    (b : t ∈ Set.Ico (W.left (n+1) (p+e*3^n))
      (W.left (n+1) (p+e*3^n) + W.mass (n+1) (p+e*3^n))) : d = e := by
  have L0 : W.left (n+1) p = W.left n p := by
    simpa using left_lift W n p 0 hp (by omega)
  have L1 : W.left (n+1) (p+3^n) = W.left n p + W.mass (n+1) p := by
    simpa using left_lift W n p 1 hp (by omega)
  have L2 : W.left (n+1) (p+2*3^n) =
      W.left n p + W.mass (n+1) p + W.mass (n+1) (p+3^n) := by
    simpa using left_lift W n p 2 hp (by omega)
  have m1 := W.nonneg (n+1) (p+3^n) (by rw [pow_succ]; omega)
  have ds : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have es : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases ds with rfl | rfl | rfl <;> rcases es with rfl | rfl | rfl <;>
    simp only [Set.mem_Ico, zero_mul, one_mul, Nat.add_zero, L0, L1, L2] at a b ⊢
  all_goals exfalso; linarith [a.1,a.2,b.1,b.2]

/-- At one precision no point belongs to two different cylinders. -/
private theorem interval_unique (W : TernaryMass) (n z y : ℕ)
    (hz : z < 3^n) (hy : y < 3^n) (t : ℝ)
    (a : t ∈ Set.Ico (W.left n z) (W.left n z + W.mass n z))
    (b : t ∈ Set.Ico (W.left n y) (W.left n y + W.mass n y)) : z = y := by
  induction n generalizing z y with
  | zero => simp at hz hy; omega
  | succ n ih =>
    have hz' : z%3^n < 3^n := Nat.mod_lt _ (by positivity)
    have hy' : y%3^n < 3^n := Nat.mod_lt _ (by positivity)
    have eq := ih _ _ hz' hy' (child_subset W n z hz a) (child_subset W n y hy b)
    obtain ⟨p,d,hp,hd,ez⟩ := lifts n z hz
    obtain ⟨q,e,hq,he,ey⟩ := lifts n y hy
    have zp : z%3^n = p := by rw [ez]; simp [Nat.mod_eq_of_lt hp]
    have yq : y%3^n = q := by rw [ey]; simp [Nat.mod_eq_of_lt hq]
    rw [zp,yq] at eq
    subst q
    rw [ez] at a
    rw [ey] at b
    have de := children_unique W n p d e hp hd he t a b
    rw [ez,ey,de]

/-- Every point in the root interval belongs to one cylinder at each depth. -/
private theorem interval_exists (W : TernaryMass) (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
    ∀ n : ℕ, ∃ z, z < 3^n ∧ t ∈ Set.Ico (W.left n z) (W.left n z + W.mass n z) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp, by simpa [left, W.start] using ht⟩
  | succ n ih =>
    obtain ⟨p,hp,mem⟩ := ih
    obtain ⟨d,hd,mem⟩ := (children W n p hp t).mp mem
    refine ⟨p+d*3^n, ?_, mem⟩
    rw [pow_succ]
    have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega

/-- Every real in [0,1) selects a compatible infinite ternary unit. Its
selected cylinder is characterized by interval membership at every depth. -/
theorem code_exists (W : TernaryMass) (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
    ∃ x : TernaryUnit, ∀ n z : ℕ, z < 3^n →
      (x.val n = z ↔ t ∈ Set.Ico (W.left n z) (W.left n z + W.mass n z)) := by
  let z : ℕ → ℕ := fun n => Classical.choose (interval_exists W t ht n)
  have spec (n : ℕ) := Classical.choose_spec (interval_exists W t ht n)
  have unit (n : ℕ) : z (n+1) % 3 ≠ 0 := by
    intro h
    have zero := W.nonunit n (z (n+1)) (spec (n+1)).1 h
    have mem := (spec (n+1)).2
    rcases mem with ⟨lo,hi⟩
    rw [zero, add_zero] at hi
    linarith
  have next (n : ℕ) : z (n+1) % 3^n = z n := by
    exact interval_unique W n _ _ (Nat.mod_lt _ (by positivity)) (spec n).1 t
      (child_subset W n _ (spec (n+1)).1 (spec (n+1)).2) (spec n).2
  let x : TernaryUnit := ⟨z,fun n => (spec n).1,unit,next⟩
  refine ⟨x,?_⟩
  intro n y hy
  constructor
  · intro e
    change z n = y at e
    rw [← e]
    exact (spec n).2
  · intro mem
    exact interval_unique W n _ _ (spec n).1 hy t (spec n).2 mem

end Collatz.InverseTree.TernaryMass
