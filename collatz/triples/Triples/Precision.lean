module

public import Triples.TurnCost
public import Triples.Returns

/-!
# One precision for bounded returns (Sections 4 and 7)

For the finitely many possible initial numerators, a nonlisted
residue eventually pays for the entire return. The remaining width
requirement comes from the signed growth estimate throughout the turn.
-/

@[expose] public section
namespace Collatz.Triples
open Grid

/-- The certificate interface requires one verified potential per grid. Only existence
enters the uniform precision argument. -/
def Graphs := ∀ d : Grid, ∃ data, d.verified data = true

/-- Finiteness is used before the trajectory is chosen. -/
theorem detection (A L : ℕ) :
    ∃ P : ℕ, ∀ K ≥ P, ∀ z : ℤ, |z| ≤ 2^A → Allowed z ∨ 61*L ≤ score 805 z K := by
  classical
  have point : ∀ z : ℤ, ∃ k, Allowed z ∨ 61*L ≤ score 805 z k := by
    intro z
    by_contra! e
    exact (e 0).1 (allowed_of_bounded (C := 61*L) (fun i => (e i).2.le))
  -- Only finitely many starting numerators are relevant. Take a maximum over those
  -- numerators before choosing the walk.
  choose k hk using point
  let I := Finset.Icc (-(2^A : ℤ)) (2^A)
  refine ⟨I.sup k,?_⟩
  intro K large z hz
  have mem : z ∈ I := Finset.mem_Icc.mpr (abs_le.mp hz)
  exact (hk z).imp_right fun le =>
    le.trans (score_mono _ _ ((Finset.le_sup mem).trans large))

/-- The extra bit accommodates equality at an exact power of two. -/
theorem SignedReturn.height_bound {z : ℕ → ℤ} {s : ℕ → ℕ} {n A i : ℕ}
    (h : SignedReturn z s n) (start : |z 0| ≤ 2^A) (hi : i ≤ n) (d : Grid) :
    height (d.mag (z i)) ≤ A+10*n+1 := by
  have growth := (signed_budget start (h.odd (Nat.zero_le n))
    (t := i) (s := s) (fun j hj => h.step j (hj.trans_le hi))
    (fun j hj => h.mono (hj.trans_le hi))).1
  have size : |z i| ≤ 2^(A+10*n) :=
    (le_mul_of_one_le_left (abs_nonneg _) (by exact one_le_pow₀ (by decide))).trans
      (growth.trans (pow_le_pow_right₀ (by decide) (by omega)))
  have nat : (z i).natAbs ≤ 2^(A+10*n) := by
    exact_mod_cast (show ((z i).natAbs : ℤ) ≤ 2^(A+10*n) by simpa using size)
  have bound := (Nat.div_le_self _ d.cofactor).trans nat
  apply Nat.succ_le_succ
  by_cases zero : d.mag (z i) = 0
  · simp [zero]
  exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
    ((Nat.log2_self_le zero).trans bound)

/-- Choose the width before choosing a return. A bound on the initial numerator and
the length controls all intermediate numerators, and extra bits can be discarded. -/
theorem return_precision (verified : Graphs) (A L : ℕ) :
    ∃ P, ∀ K ≥ P, ∀ (z : ℕ → ℤ) (x s : ℕ → ℕ) (n : ℕ), SignedReturn z s n →
      n ≤ L → |z 0| ≤ 2^A → (∀ i < n, Matches (x i) (z i) K) →
      SignedReturn.Pays z x s n K := by
  obtain ⟨P,detect⟩ := detection A L
  refine ⟨P+24+A+10*L,?_⟩
  intro K wide z x s n h len small obs
  -- A high score pays for the return at once. Otherwise the allowed residue
  -- determines a grid, where the size dichotomy selects the certificate.
  rcases detect K (by omega) _ small with allow | high
  · obtain ⟨d,first⟩ := classify allow
    rcases h.ranges first with large | ready
    · obtain ⟨data,ok⟩ := verified d
      exact h.large_pay ok first large (fun i hi =>
        (h.height_bound small hi.le d).trans (by omega)) obs
    · exact h.small_pay ready (by omega) obs
  · apply SignedReturn.costly h.pos
    rw [score_eq (by decide : (805 : ℤ)%2 = 1) (obs 0 h.pos)]
    omega

/-- Combine the detection and return bounds at a common precision to obtain the cycle
test used in the block argument. -/
theorem tests_of_graphs (verified : Graphs) (A L : ℕ) : ∃ P, CycleTest A L P := by
  obtain ⟨P,test⟩ := return_precision verified A L
  refine ⟨P,?_⟩
  intro n z x s pos len start small eq step obs
  simpa [start] using (test P le_rfl z x s n ⟨pos,eq,step⟩ len small obs).1

end Collatz.Triples
