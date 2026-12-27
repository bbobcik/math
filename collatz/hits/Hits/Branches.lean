module

public import Hits.Scan

/-! # Splitting a large reduction into disjoint subtrees -/

@[expose] public section
namespace Collatz.Hits

theorem qBranch {w : List ℕ} {n : ℕ} (r : ℕ)
    (bounds : (scan 1 1 2 1 1 w = r ∧ (r ≤ 2 ∨ matchesEnd w 12 = false) ∧
      (r ≤ 5 ∨ checkFive 1 1 w 23 = true)))
    (more : allGaps (fun g => qTree (g::w) n) r = true) : qTree w (n+1) = true := by
  rw [qTree]
  simp only [bounds.1,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  exact .inr ⟨⟨bounds.2.1,bounds.2.2⟩,.inr more⟩

theorem branch {f : ℕ → Bool} {n : ℕ} (h : f (n+1) = true) (next : allGaps f n = true) :
    allGaps f (n+1) = true := by rw [allGaps,h,next]; rfl

end Collatz.Hits
