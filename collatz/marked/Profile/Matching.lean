import Profile.Finite

/-!
# Coupling two finite laws by matching a statistic

A and B can be different sample spaces. The only comparison between
them concerns their labels in a common finite set. For each label we
pair the smaller of its two masses using the product of the two
conditional distributions. The two unpaired remainders then have
equal mass and can be coupled arbitrarily.

The bound uses one test of the label, namely the indicator of labels
with excess mass on the first side. Consequently there is no factor
for the size of the label set. This matters when the labels are entire
histories rather than individual counts.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Finite
open Finset
open scoped Classical
variable {α β ι : Type}
variable {S : Set α} {T : Set β} {P : Form α} {Q : Form β}

/-- Restriction of P to the fiber f = i, without normalization.
The definition itself does not require the index set to be finite. -/
def part (P : Form α) (f : α → ι) (i : ι) : Form α where
  toFun F := P (fun a => if f a = i then F a else 0)
  map_add' F G := by
    have e : (fun a => if f a = i then (F+G) a else 0) =
        (fun a => if f a = i then F a else 0) + (fun a => if f a = i then G a else 0) := by
      funext a; simp only [Pi.add_apply]; split <;> simp
    rw [e,map_add]
  map_smul' c F := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← scalar]
    simp only [mul_ite,mul_zero]

/-- Restricting a positive measure shrinks its support to the fiber. -/
theorem On.part (hp : On S P) (f : α → ι) (i : ι) :
    On {a | a ∈ S ∧ f a = i} (Finite.part P f i) := by
  intro F hF
  apply hp
  intro a ha
  split
  next h => exact hF a ⟨ha,h⟩
  next => exact le_rfl

variable [Fintype ι]

/-- Summing the restrictions reconstructs the original integral. -/
theorem partition_sum (P : Form α) (f : α → ι) (F : α → ℝ) :
    ∑ i, part P f i F = P F := by
  change (∑ i, P (fun a => if f a = i then F a else 0)) = _
  rw [← map_sum]
  congr 1
  funext a
  simp [Finset.sum_apply]

/-- Compute a statistic test by summing it against its label masses. -/
theorem by_label (P : Form α) (f : α → ι) (Z : ι → ℝ) :
    P (fun a => Z (f a)) = ∑ i, Z i * part P f i 1 := by
  rw [← partition_sum P f (fun a => Z (f a))]
  apply sum_congr rfl
  intro i _
  rw [← scalar]
  change P (fun a => if f a = i then Z (f a) else 0) =
    P (fun a => if f a = i then Z i * 1 else 0)
  congr 1
  funext a
  split <;> simp_all

/-- Pair only samples with the same label. The resulting measure is
generally a subprobability, whose two marginals we must still complete. -/
def common (P : Form α) (Q : Form β) (f : α → ι) (g : β → ι) : Form (α × β) :=
  ∑ i, fit (part P f i) (part Q g i)

/-- The paired part is positive and never changes the label. -/
theorem common_on (hp : On S P) (hq : On T Q) (f : α → ι) (g : β → ι) :
    On {z : α × β | z.1 ∈ S ∧ z.2 ∈ T ∧ f z.1 = g z.2} (common P Q f g) := by
  intro F h
  rw [common,LinearMap.sum_apply]
  refine sum_nonneg fun i _ => (hp.part f i).fit (hq.part g i) _ ?_
  rintro ⟨a,b⟩ ⟨⟨ha,he⟩,⟨hb,he'⟩⟩
  exact h _ ⟨ha,hb,he.trans he'.symm⟩

/-- Neither marginal of the paired part takes more than is available.
Use a *single* partition of the sample space for each sum. -/
theorem common_left (hp : On S P) (hq : On T Q) (f : α → ι) (g : β → ι) :
    On S (P - image (common P Q f g) Prod.fst) := by
  intro F h
  change 0 ≤ P F - common P Q f g (fun z => F z.1)
  rw [sub_nonneg, common, LinearMap.sum_apply, ← partition_sum P f F]
  exact sum_le_sum fun i _ => fit_left (hp.part f i) (hq.part g i) F (fun a ha => h a ha.1)

/-- The residual positive measure on the second space. -/
theorem common_right (hp : On S P) (hq : On T Q) (f : α → ι) (g : β → ι) :
    On T (Q - image (common P Q f g) Prod.snd) := by
  intro G h
  change 0 ≤ Q G - common P Q f g (fun z => G z.2)
  rw [sub_nonneg, common, LinearMap.sum_apply, ← partition_sum Q g G]
  exact sum_le_sum fun i _ => fit_right (hp.part f i) (hq.part g i) G (fun b hb => h b hb.1)

/-- The remaining mass is exactly the discrepancy on the set of labels
where the first law has more mass. This is the finite maximal coupling
identity, in the convention that a single event suffices. -/
theorem common_mass (hp : On S P) (hq : On T Q) (f : α → ι) (g : β → ι)
    {e : ℝ} (h : ∀ Z : ι → ℝ, (∀ i, |Z i| ≤ 1) →
      |P (fun a => Z (f a)) - Q (fun b => Z (g b))| ≤ e) :
    P 1 - common P Q f g 1 ≤ e := by
  -- Select precisely the labels where P has surplus. The sum of those surpluses
  -- is one minus the mass already paired in equal labels.
  let Z := fun i => if part Q g i 1 ≤ part P f i 1 then (1:ℝ) else 0
  have he := (le_abs_self _).trans (h Z (by intro i; unfold Z; split <;> norm_num))
  rw [by_label, by_label Q, ← sum_sub_distrib] at he
  refine le_trans ?_ he
  rw [← partition_sum P f 1, common,LinearMap.sum_apply, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [fit_mass (hp.part f i) (hq.part g i)]
  unfold Z
  split
  next h' => simp [min_eq_right h']
  next h' => simp [min_eq_left (not_le.mp h').le]

/-- Both marginals of a joint law are specified on *all* real tests. -/
structure Couples (S : Set α) (T : Set β) (P : Form α) (Q : Form β)
    (J : Form (α × β)) : Prop where
  pos : On (S ×ˢ T) J
  left : ∀ F : α → ℝ, J (fun z => F z.1) = P F
  right : ∀ G : β → ℝ, J (fun z => G z.2) = Q G

/-- Couple the old sample a to the new sample b. Any event H on pairs
dominated by F(a) on matching labels costs at most P(F) plus e, provided
F is nonnegative and H ≤ 1 everywhere on the support. This form will
control all thresholds with the same coupling. -/
theorem match_labels (hp : Law S P) (hq : Law T Q) (hs : S.Finite) (ht : T.Finite)
    (f : α → ι) (g : β → ι) {e : ℝ}
    (h : ∀ Z : ι → ℝ, (∀ i, |Z i| ≤ 1) →
      |P (fun a => Z (f a)) - Q (fun b => Z (g b))| ≤ e) :
    ∃ J : Form (α × β), Couples S T P Q J ∧
      ∀ F : α → ℝ, ∀ H : α × β → ℝ, (∀ a ∈ S, 0 ≤ F a) →
        (∀ a ∈ S, ∀ b ∈ T, H (a,b) ≤ 1) →
        (∀ a ∈ S, ∀ b ∈ T, f a = g b → H (a,b) ≤ F a) → J H ≤ P F + e := by
  -- Retain the original samples in each product. Replacing them by their labels
  -- would lose the information needed to bound the old discrepancy.
  let C := common P Q f g
  let L := P - image C Prod.fst
  let R := Q - image C Prod.snd
  have hl : On S L := common_left hp.pos hq.pos f g
  have hr : On T R := common_right hp.pos hq.pos f g
  have hc := common_on hp.pos hq.pos f g
  -- Removing the same paired mass from both sides leaves equal totals. Pair the
  -- leftovers once, allowing all their labels to disagree.
  have he : L 1 = R 1 := by
    change P 1 - C 1 = Q 1 - C 1
    rw [hp.unit,hq.unit]
  obtain ⟨h₁,h₂⟩ := fit_equal hl hr hs ht he
  refine ⟨C + fit L R, ⟨?_,?_,?_⟩,?_⟩
  · intro F hF
    exact add_nonneg (hc F fun z hz => hF z ⟨hz.1,hz.2.1⟩) (hl.fit hr F hF)
  · intro F
    rw [LinearMap.add_apply,h₁]
    exact add_sub_cancel _ _
  · intro G
    rw [LinearMap.add_apply,h₂]
    exact add_sub_cancel _ _
  · intro F H hf hh hm
    rw [LinearMap.add_apply]
    apply add_le_add
    · have hle : C H ≤ C (fun z => F z.1) :=
        hc.mono fun z hz => hm _ hz.1 _ hz.2.1 hz.2.2
      exact hle.trans (sub_nonneg.mp (hl F hf))
    · have hle : fit L R H ≤ fit L R 1 :=
        (hl.fit hr).mono fun z hz => hh _ hz.1 _ hz.2
      rw [fit_mass hl hr, min_eq_left he.le] at hle
      exact hle.trans (common_mass hp.pos hq.pos f g h)

end Collatz.Profile.Finite
