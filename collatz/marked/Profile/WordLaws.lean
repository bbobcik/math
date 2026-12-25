import Profile.Matching

/-!
# The two probability laws on words

The first law chooses a pruned path uniformly at its own depth. Its
denominator is bounded below by the upstream constant-factor theorem.
The second law simply samples all words with independent bits. The two
laws have the same finite ambient space but usually different support.

We also describe the law obtained by extending a test with fresh
independent trials. It models the proposed continuation at a block
boundary, before adjusting the first coordinate in the coupling.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge Collatz.Profile.Finite

/-- All Boolean words of length k, whether or not they give an inverse path. -/
def space (k : ℕ) : Set Word := {w | w.length = k}

/-- The upstream enumeration covers exactly this set of words. -/
theorem finite_space (k : ℕ) : (space k).Finite :=
  Set.Finite.ofFinset (MathFind.Signed.words k) (fun _ => MathFind.Signed.words_mem)

/-- The independent probability as a linear functional. -/
def trials (k : ℕ) : Form Word where
  toFun := avg k
  map_add' := avg_add k
  map_smul' := avg_mul k

/-- The probability is supported on length-k words and has mass one. -/
theorem trials_law (k : ℕ) : Law (space k) (trials k) := by
  refine ⟨?_,avg_const _ _⟩
  intro F hF
  change 0 ≤ avg k F
  rw [MathFind.Signed.avg_words]
  apply Finset.sum_nonneg
  intro w hw
  exact mul_nonneg (by unfold MathFind.Signed.unitMass; positivity)
    (hF w (MathFind.Signed.words_mem.mp hw))

/-- The normalized pruned law. For a unit root each surviving word has
probability 1/countStar k x, because the tree pays q^k per path. -/
def tree (k : ℕ) (x : ℤ) : Form Word where
  toFun Z := pruned k x Z / total k x
  map_add' F G := by
    change pruned k x (F+G) / total k x = pruned k x F / total k x + pruned k x G / total k x
    simp only [pruned,Pi.add_apply,add_mul,paths_add,add_div]
  map_smul' c F := by
    change pruned k x (c • F) / total k x = c * (pruned k x F / total k x)
    simp only [pruned,Pi.smul_apply,smul_eq_mul,mul_assoc,paths_mul,mul_div_assoc]

/-- Positivity before dividing by the total mass. The induction includes
a dead child, whose entire contribution to the pruned sum will be zero. -/
theorem pruned_on (k : ℕ) (x : ℤ) (F : Word → ℝ)
    (hF : ∀ w ∈ space k, 0 ≤ F w) : 0 ≤ pruned k x F := by
  -- Each summand in the first-edge recursion sees a tail of the correct length.
  -- Use positivity there without making any assumption on longer words.
  induction k generalizing x F with
  | zero =>
    have h := hF [] rfl
    simp only [pruned, paths, live]
    split <;> simp [h]
  | succ k ih =>
    have hp (b : Bool) (z : ℤ) : 0 ≤ pruned k z (fun w => F (b::w)) := by
      exact ih z _ fun w hw => hF _ (show (b::w).length = k+1 by
        rw [List.length_cons,show w.length = k from hw])
    rw [pruned_succ]
    have hq : 0 ≤ q := by norm_num [q]
    apply add_nonneg (mul_nonneg hq (hp _ _))
    split
    · exact mul_nonneg hq (hp _ _)
    · exact le_rfl

/-- This hypothesis on the root is what makes the first law a probability. -/
theorem tree_law (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) : Law (space k) (tree k x) := by
  have ht := total_pos k x hx
  exact ⟨fun F hF => div_nonneg (pruned_on k x F hF) ht.le, div_self ht.ne'⟩

/-- Average only the last d letters, keeping the prefix fixed. -/
def fresh (d : ℕ) (G : Word → ℝ) (u : Word) : ℝ := avg d (fun v => G (u++v))

/-- An expectation of a bounded test stays bounded. This is used to
control the change in normalization between the two levels. -/
theorem law_abs {α : Type} {S : Set α} {P : Form α} (hp : Law S P)
    (F : α → ℝ) (hf : ∀ a ∈ S, |F a| ≤ 1) : |P F| ≤ 1 := by
  -- The bounds −1 and 1 are needed only on the support. This permits tests
  -- defined by a different formula on words of other lengths.
  have hl := hp.pos.mono (F:=fun _ => -1) (G:=F) fun a ha => (abs_le.mp (hf a ha)).1
  have hu := hp.pos.mono (F:=F) (G:=1) fun a ha => (abs_le.mp (hf a ha)).2
  rw [Finite.const,hp.unit,mul_one] at hl
  rw [hp.unit] at hu
  exact abs_le.mpr ⟨hl,hu⟩

/-- For a cut on the block grid, averaging over a shared continuation
preserves the restriction to visible counts in the earlier part. -/
theorem Reads.fresh {k d : ℕ} {G : Word → ℝ} (hg : Reads d (k+d) G)
    (hk : d ∣ k) : Reads d k (Profile.fresh d G) := by
  constructor
  · intro u hu
    exact law_abs (trials_law d) (fun v => G (u++v)) fun v hv =>
      hg.bound _ (by rw [List.length_append,hu,show v.length = d from hv])
  · intro u v hu hv he
    exact avg_eqOn d fun w hw => hg.same _ _
      (by simp [hu,hw]) (by simp [hv,hw]) (visible_append he hu hv hk w _)

/-- Membership of the concatenation. This is used for both coordinates
of a joint law and also when verifying the support of a suffix test. -/
theorem append_mem {k d : ℕ} {u v : Word} (hu : u ∈ space k) (hv : v ∈ space d) :
    u++v ∈ space (k+d) := List.length_append.trans (congrArg₂ Nat.add hu hv)

end Collatz.Profile
