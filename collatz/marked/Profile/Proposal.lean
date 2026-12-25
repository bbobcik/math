import Profile.Grid

/-!
# Appending the same fresh bits on both sides

The proposed first marginal starts with a uniform leaf at the old
depth. The desired first marginal has the new depth. To compare them
we must divide the two tree measures by *different* masses. In contrast,
the second marginal already has the desired product law, because the
fresh block is independent of the old pair.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge Collatz.Profile.Finite

/-- Uniform probability comparison at consecutive complete grid steps. -/
def GridBound (d : ℕ) (B c : ℝ) : Prop :=
  ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x → ∀ G : Word → ℝ, Grid d (k+d) G →
    |tree k x (fresh d G) - tree (k+d) x G| ≤ B * rate c k

/-- One estimate compares the unnormalized tests, another compares the
masses. Multiply the latter by an average already bounded by one. -/
theorem normalize_grid {d : ℕ} {B c : ℝ} (hB : 0 < B)
    (h : ∀ k : ℕ, ∀ x : ℤ, ∀ G : Word → ℝ, Grid d (k+d) G →
      |pruned (k+d) x G - pruned k x (fresh d G)| ≤ B * rate c k) :
    ∃ C : ℝ, 0 < C ∧ GridBound d C c := by
  obtain ⟨a,_,ha,_,hb⟩ := profile_bounds
  refine ⟨2*B/a,by positivity,?_⟩
  intro k x hx G hg
  have ht := total_pos k x hx
  have hu := total_pos (k+d) x hx
  -- The constant test belongs to the same grid class. It controls the error
  -- caused by the different denominators of the two probability measures.
  have he : |total (k+d) x - total k x| ≤ B * rate c k := by
    have hc := h k x (fun _ => 1) ⟨fun _ _ => by norm_num, fun _ _ _ _ _ => rfl⟩
    have hf : fresh d (fun _ => 1) = fun _ => 1 := funext fun _ => avg_const d 1
    rw [hf] at hc
    exact hc
  have hv := law_abs (tree_law (k+d) x hx) G hg.bound
  have hi : tree k x (fresh d G) - tree (k+d) x G =
      ((pruned k x (fresh d G) - pruned (k+d) x G) +
        tree (k+d) x G * (total (k+d) x - total k x)) / total k x := by
    change pruned k x _ / total k x - pruned (k+d) x G / total (k+d) x =
      (_ + pruned (k+d) x G / total (k+d) x * _) / _
    field_simp
    ring
  have hr := rate_pos c k
  rw [hi, abs_div, abs_of_pos ht, div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ ha ((hb x hx).2.2 k).1
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm,abs_mul]
  exact (add_le_add (h k x G hg) (mul_le_mul hv he (abs_nonneg _) zero_le_one)).trans_eq
    (by ring)

/-- The only analytic input to the whole-path construction. All later
arguments are finite couplings and summation of the resulting tails. -/
theorem grid_bound :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ GridBound (2^60) B c := by
  obtain ⟨K,c,hK,hc,h⟩ := blocks Marked.block_settings
  have hd : 0 < (2:ℕ)^60 := by positivity
  have he : Even ((2:ℕ)^60) := even_iff_two_dvd.mpr (dvd_pow_self _ (by decide))
  obtain ⟨A,hA,hg⟩ := grid_mass hd hK hc h (prune_small hd he hK hc h)
  obtain ⟨C,hC,hb⟩ := normalize_grid hA hg
  exact ⟨C,c/2,hC,by positivity,hb⟩

/-- A pair of chronological inverse and trial words. -/
abbrev Pair := Word × Word

/-- The required marginals at depth k. -/
abbrev Joint (k : ℕ) (x : ℤ) (J : Form Pair) :=
  Couples (space k) (space k) (tree k x) (trials k) J

/-- Realize the fresh block once and append that same word on both
sides. This leaves the difference in the two final counts unchanged. -/
def shared (p : Pair × Word) : Pair := (p.1.1 ++ p.2, p.1.2 ++ p.2)

/-- The joint proposal keeps the old words and the trial suffix
separate. This makes its old discrepancy available in the next proof. -/
def proposal (J : Form Pair) (d : ℕ) : Form (Pair × Word) := tensor J (trials d)

/-- The ambient finite set for the proposal. -/
def sample (k d : ℕ) : Set (Pair × Word) := (space k ×ˢ space k) ×ˢ space d

/-- Every sample has both old words of length k and one new word of length d. -/
theorem sample_finite (k d : ℕ) : (sample k d).Finite :=
  ((finite_space k).prod (finite_space k)).prod (finite_space d)

/-- The first coordinate of the proposed pair uses exactly the fresh
continuation in the grid bound. -/
theorem proposal_left {k : ℕ} {x : ℤ} {J : Form Pair} (hj : Joint k x J)
    (d : ℕ) (G : Word → ℝ) :
    proposal J d (fun p => G (shared p).1) = tree k x (fresh d G) :=
  hj.left (fresh d G)

/-- The second coordinate needs no correction. Trial blocks concatenate
with precisely their original product probabilities. -/
theorem proposal_right {k : ℕ} {x : ℤ} {J : Form Pair} (hj : Joint k x J)
    (d : ℕ) (G : Word → ℝ) :
    proposal J d (fun p => G (shared p).2) = trials (k+d) G :=
  (hj.right (fresh d G)).trans (avg_cat k d G).symm

/-- The joint proposal has mass one because the old trial marginal did. -/
theorem proposal_law {k : ℕ} {x : ℤ} {J : Form Pair} (hj : Joint k x J)
    (d : ℕ) : Law (sample k d) (proposal J d) :=
  ⟨hj.pos.tensor (trials_law d).pos,
    (proposal_right hj d 1).trans (trials_law _).unit⟩

/-- Match count labels of the proposed and desired first word. The
auxiliary sample includes the old pair, so the estimate can compare
any new event to an event at the preceding horizon. -/
theorem adjust {d k : ℕ} {x : ℤ} {J : Form Pair} {B c : ℝ}
    (hb : GridBound d B c) (hx : ¬3 ∣ x) (hj : Joint k x J) :
    ∃ L : Form ((Pair × Word) × Word),
      Couples (sample k d) (space (k+d)) (proposal J d) (tree (k+d) x) L ∧
      ∀ F : Pair × Word → ℝ, ∀ H : (Pair × Word) × Word → ℝ,
        (∀ p ∈ sample k d, 0 ≤ F p) →
        (∀ p ∈ sample k d, ∀ w ∈ space (k+d), H (p,w) ≤ 1) →
        (∀ p ∈ sample k d, ∀ w ∈ space (k+d), Agree d (k+d) (shared p).1 w →
          H (p,w) ≤ F p) →
        L H ≤ proposal J d F + B * rate c k := by
  -- The left sample records the old pair and the newly drawn block. Only its
  -- proposed first coordinate determines the matching label.
  let f := fun p => record d (k+d) (shared p).1
  let g := record d (k+d)
  have he (Z : (Fin (k+d+1) → Fin (k+d+1)) → ℝ) (hz : ∀ i, |Z i| ≤ (1:ℝ)) :
      |proposal J d (fun p => Z (f p)) - tree (k+d) x (fun w => Z (g w))| ≤ B * rate c k := by
    have hp : proposal J d (fun p => Z (f p)) = tree k x (fresh d (fun w => Z (g w))) :=
      proposal_left hj d (fun w => Z (g w))
    rw [hp]
    exact hb k x hx _ ⟨fun _ _ => hz _,fun _ _ _ _ h => congrArg Z (record_iff.mpr h)⟩
  -- This is the only random adjustment. Keeping the rest of the proposal intact
  -- leaves the trial marginal unchanged.
  obtain ⟨L,hL,h⟩ := match_labels (proposal_law hj d) (tree_law _ _ hx)
    (sample_finite k d) (finite_space _) f g he
  exact ⟨L,hL,fun F H hf hh hm => h F H hf hh
    (fun p hp w hw heq => hm p hp w hw (record_iff.mp heq))⟩

end Collatz.Profile
