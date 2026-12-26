module

public import Triples.OriginCheck
public import Triples.Lock

/-!
# Excluding every unmarked origin (Appendix B)

The saturated map is a total function. Only its behavior up to
the first visit to 2743 matters. If an unmarked origin led there,
a smaller unmarked origin would do so too. The closed-walk test
is what permits this descent even off the distinguished cycle.
-/

@[expose] public section
namespace Collatz.Triples.Grid

/-- Iterate the executable successor on magnitudes. Its saturated subtraction keeps
the search defined even outside a valid path. -/
def run (a : ℕ) (n : ℕ) := neg23.next^[n] a

/-- Isolate the last transition when extending a checked prefix by one step. -/
theorem run_step (a n : ℕ) : run a (n+1) = neg23.next (run a n) :=
  Function.iterate_succ_apply' _ _ _

/-- Isolate the first transition to restart a search at the next magnitude. -/
theorem run_shift (a n : ℕ) : run a (n+1) = run (neg23.next a) n :=
  Function.iterate_succ_apply _ _ _

/-- A successful avoidance test returns to the specified endpoint without visiting
2743 at any earlier time. -/
theorem avoids_sound {a b k : ℕ} (h : avoids b k a = true) :
    run a k = b ∧ ∀ j < k, run a j ≠ 2743 := by
  induction k generalizing a with
  | zero => simp [avoids] at h; exact ⟨h,by omega⟩
  | succ k ih =>
    simp only [avoids,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨eq,ne⟩ := ih h.2
    refine ⟨(run_shift a k).trans eq,?_⟩
    rintro (_|j) hj
    · exact h.1
    · rw [run_shift]; exact ne j (by omega)

/-- Periodicity of this particular witness is checked by reduction,
without having to classify the other cycles. -/
theorem avoids_forever {a : ℕ} (h : avoids a 12 a = true) (j : ℕ) : run a j ≠ 2743 := by
  obtain ⟨eq,ne⟩ := avoids_sound h
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < 12
    · exact ne j small
    rw [show j = j-12+12 by omega]
    change neg23.next^[j-12+12] a ≠ _
    rw [Function.iterate_add_apply]
    change run (run a 12) (j-12) ≠ _
    rw [eq]
    exact ih _ (by omega)

/-- A first visit from an unmarked origin would produce a smaller unmarked origin with
a visit. This is the descent used to eliminate such starts. -/
theorem descend_unmarked {low a k j : ℕ} (h : outside low k a = true)
    (reach : run a j = 2743) :
    ∃ b t, b < low ∧ marked b = false ∧ run b t = 2743 ∧ ∃ v, run a v = b ∧ v+t = j := by
  induction k generalizing a j with
  | zero => exact (avoids_forever h j reach).elim
  | succ k ih =>
    simp only [outside,Bool.and_eq_true,bne_iff_ne] at h
    cases j with
    | zero => exact (h.1 reach).elim
    | succ j =>
      rw [run_shift] at reach
      by_cases lt : neg23.next a < low
      · exact ⟨_,j,lt,by simpa [lt] using h.2,reach,1,rfl,by omega⟩
      obtain ⟨b,t,small,no,hit,v,hv,le⟩ := ih (by simpa [lt] using h.2) reach
      exact ⟨b,t,small,no,hit,v+1,by rw [run_shift,hv],by omega⟩

/-- A check on indices suffices because the first 2^21 indices enumerate the odd
magnitudes below 2^22. -/
def OriginCertificate := Sieve.check originTest 0 21 = true

/-- The arithmetic conditions on every visited magnitude are supplied
by the inverse-history proof. The first hit can occur at time zero. -/
theorem must_mark (cert : OriginCertificate) {a j : ℕ} (small : a < 2^22)
    (reach : run a j = 2743)
    (ok : ∀ t ≤ j, run a t%2 = 1 ∧ neg23.admits (run a t) = true) :
    marked a = true := by
  induction a using Nat.strong_induction_on generalizing j with
  | h a ih =>
    obtain ⟨odd,mask⟩ := ok 0 (Nat.zero_le j)
    change a%2 = 1 at odd
    change neg23.admits a = true at mask
    have test := Sieve.checked _ _ _ cert (a/2) (by omega) (by omega)
    simp only [originTest,show 2*(a/2)+1 = a by omega,mask,Bool.not_true,Bool.false_or] at test
    by_contra! no
    rw [ite_eq_right no] at test
    obtain ⟨b,t,lt,miss,hit,v,hv,le⟩ := descend_unmarked test reach
    have admissible : ∀ u ≤ t, run b u%2 = 1 ∧ neg23.admits (run b u) = true := by
      intro u hu
      have eq : run a (u+v) = run b u := by
        unfold run at *
        rw [Function.iterate_add_apply,hv]
      rw [← eq]
      exact ok _ (by omega)
    have := ih b lt (lt.trans small) hit admissible
    simp [miss] at this

end Collatz.Triples.Grid
