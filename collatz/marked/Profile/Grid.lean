import Profile.WordLaws

/-!
# Consecutive laws of observed block counts

The short remainder goes first, so that successive extensions always
have length d. At horizon k a cut j belongs to the grid when k−j is
a multiple of d. Such a grid is unchanged on the old prefix after
appending a complete block.

The quantitative statement compares the history of the deeper uniform
law to the entire shallower history with one fresh trial block. It is
stronger than the comparison of the last count and weaker than a
comparison on individual bit strings.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge

/-- Two words have the same counts at every grid cut. The initial
partial block is included. This relation does not inspect intermediate bits. -/
def Agree (d k : ℕ) (u v : Word) : Prop :=
  ∀ j ≤ k, d ∣ k-j → ones (u.take j) = ones (v.take j)

/-- Tests available to the matching procedure at arbitrary horizons. -/
structure Grid (d k : ℕ) (G : Word → ℝ) : Prop where
  bound : ∀ w ∈ space k, |G w| ≤ 1
  same : ∀ u v, u ∈ space k → v ∈ space k → Agree d k u v → G u = G v

/-- When k is a multiple of d these are the visible tests of the
original signed estimate. -/
theorem Grid.reads {d k : ℕ} {G : Word → ℝ} (h : Grid d k G) (hk : d ∣ k) :
    Reads d k G := by
  refine ⟨h.bound,?_⟩
  intro u v hu hv he
  apply h.same u v hu hv
  intro j hj hd
  have ht := Nat.dvd_sub hk hd
  rw [Nat.sub_sub_self hj] at ht
  exact he j hj ht

/-- Fixing a common initial bit preserves agreement of the remaining
counts. Zero is the only possible grid index with no predecessor. -/
theorem Grid.cons {d k : ℕ} {G : Word → ℝ} (h : Grid d (k+1) G) (b : Bool) :
    Grid d k (fun w => G (b::w)) := by
  -- Prepending the same bit translates both counts by the same amount at every
  -- positive cut. At cut zero the two prefixes are empty.
  have hm (w) (hw : w ∈ space k) : b::w ∈ space (k+1) :=
    congrArg Nat.succ (show w.length = k from hw)
  refine ⟨fun w hw => h.bound _ (hm w hw), ?_⟩
  intro u v hu hv he
  apply h.same _ _ (hm u hu) (hm v hv)
  intro j hj hd
  cases j with
  | zero => rfl
  | succ j =>
    rw [Nat.succ_sub_succ_eq_sub] at hd
    cases b <;> simp only [List.take_succ_cons, ones, he j (by omega) hd]

/-- A finite label for matching. Entries at unused positions are zero.
The range restriction follows from taking a prefix and needs no
assumption about the length of the input word. -/
def record (d k : ℕ) (w : Word) : Fin (k+1) → Fin (k+1) :=
  fun i => if d ∣ k-i.val then
    ⟨ones (w.take i.val), by
      have h := High.ones_le_length (w.take i.val)
      rw [List.length_take] at h
      omega⟩
    else 0

/-- Equality of finite labels is exactly agreement on the indicated cuts. -/
theorem record_iff {d k : ℕ} {u v : Word} : record d k u = record d k v ↔ Agree d k u v := by
  constructor
  · intro h j hj hd
    have e := congrArg Fin.val (congrFun h ⟨j,by omega⟩)
    simpa only [record,hd,↓reduceIte] using e
  · intro h
    funext j
    apply Fin.ext
    unfold record
    split
    next hd => exact h j.val (by omega) hd
    next => rfl

/-- A scalar form of the pruning estimate for arbitrary histories at a
block boundary. The observable at that boundary can include a test on
the actual previous block counts. -/
private theorem prune_compare (k : ℕ) (x : ℤ) (G : Word → ℝ) :
    pruned k x G - 2/3 * full k x G = observe k x G pruneError := by
  unfold pruned observe
  rw [full_paths, ← paths_mul, ← paths_sub]
  apply paths_congr
  intro w _ y
  unfold pruneError
  ring

/-- First append one block at a multiple of d. Replace pruning at the
later cut, append a fresh block to the unpruned law, and restore pruning
at the earlier cut. The costs are uniform in the whole test. -/
theorem aligned {d : ℕ} {B c : ℝ} (hc : 0 < c) (hb : BlockBound d B c)
    (hp : Small d c pruneError) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, ∀ x : ℤ, ∀ G : Word → ℝ, Grid d (h*d+d) G →
      |pruned (h*d+d) x G - pruned (h*d) x (fresh d G)| ≤ C * rate c (h*d) := by
  obtain ⟨A,hA,hp⟩ := hp
  refine ⟨2*A+2/3*B, by positivity, ?_⟩
  intro h x G hg
  have ht := hg.reads (dvd_add (dvd_mul_left _ _) (dvd_refl _))
  -- Apply the pruning comparison once at the deeper level and once to the
  -- averaged old test. Only the intervening unpruned comparison uses the full
  -- block estimate.
  have hs := ht.fresh (dvd_mul_left _ _)
  have hu := hp (h+1) x G (by rw [Nat.succ_mul]; exact ht)
  rw [Nat.succ_mul] at hu
  have hu' := hu.trans (mul_le_mul_of_nonneg_left
    (rate_mono hc (show h*d ≤ h*d+d by omega)) hA.le)
  have hl := hp h x _ hs
  have he : |full (h*d+d) x G - full (h*d) x (fresh d G)| ≤ B * rate c (h*d) :=
    hb _ _ _ ht
  rw [← prune_compare] at hu' hl
  rw [abs_le] at hu' hl he ⊢
  constructor <;> linarith only [hu'.1,hu'.2,hl.1,hl.2,he.1,he.2]

/-- At most two children at each of the r initial ticks. The placement
of those ticks at the beginning is essential. Both terms then start
their remaining experiments from the very same child. -/
private theorem prefix_grid {d k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x : ℤ, ∀ G : Word → ℝ, Grid d (k+d) G →
      |pruned (k+d) x G - pruned k x (fresh d G)| ≤ a)
    (r : ℕ) (x : ℤ) (G : Word → ℝ) (hg : Grid d (r+k+d) G) :
    |pruned (r+k+d) x G - pruned (r+k) x (fresh d G)| ≤ 2^r*a := by
  induction r generalizing x G with
  | zero => simp only [zero_add] at hg; simpa using h x G hg
  | succ r ih =>
    rw [Nat.succ_add, Nat.succ_add] at hg ⊢
    have h₀ := ih (2*x) _ (hg.cons false)
    have h₁ := ih ((2*x-1)/3) _ (hg.cons true)
    have hp : 0 ≤ 2^r*a := by positivity
    rw [pruned_succ, pruned_succ, pow_succ]
    have he (b) : (fun w => fresh d G (b::w)) = fresh d (fun w => G (b::w)) := rfl
    simp only [he,q]
    rw [abs_le] at h₀ h₁
    split <;> rw [abs_le] <;> constructor <;>
      linarith only [hp,h₀.1,h₀.2,h₁.1,h₁.2]

/-- Convert the arbitrary-prefix comparison to an absolute rate in k. -/
theorem grid_mass {d : ℕ} (hd : 0 < d) {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hb : BlockBound d B c) (hp : Small d c pruneError) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ∀ G : Word → ℝ, Grid d (k+d) G →
      |pruned (k+d) x G - pruned k x (fresh d G)| ≤ C * rate (c/2) k := by
  obtain ⟨A,hA,h⟩ := aligned hc hb hp hB
  refine ⟨2^d * A * Real.exp (c * Real.log (2+(d:ℝ))^2),by positivity,?_⟩
  intro k x G hg
  -- Taking the remainder at the beginning preserves the last block and every
  -- earlier cut on the shortened grid.
  let r := k%d
  let n := k/d
  have hr : r ≤ d := (Nat.mod_lt k hd).le
  have he : r+n*d = k := by rw [Nat.mul_comm n d]; exact Nat.mod_add_div k d
  have hu := rate_pos c (n*d)
  rw [← he] at hg ⊢
  refine (prefix_grid (mul_nonneg hA.le hu.le) (h n) r x G hg).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hr)
    (mul_le_mul_of_nonneg_left (rate_shift hc d (n*d) r hr) hA.le) (by positivity)
    (by positivity)

end Collatz.Profile
