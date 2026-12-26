module

public import Triples.Imitation
public import Triples.Minimum

/-!
# Attaining the twelve corrections (Sections 3 and 8)

The approach to the negative cycle contributes two rows of zero cost.
Thereafter a full turn contributes 19 divisions and 16 triples. The
first fourteen prefixes therefore determine both the slope test and
the attainable total at every length.
-/

@[expose] public section
namespace Collatz.Triples

/-- Prefix sums on either side of a cut. -/
theorem prefix_split (f : ℕ → ℕ) (a b : ℕ) :
    prefixSum f (a+b) = prefixSum f a + prefixSum (fromTime f a) b := by
  induction b with
  | zero => simp [prefixSum]
  | succ b ih =>
    rw [← Nat.add_assoc,prefixSum,ih]
    simp only [prefixSum,fromTime,Nat.add_assoc]

/-- Every block of p consecutive entries of a periodic list has the
same sum as the initial block. -/
theorem period_sum {p : ℕ} (f : ℕ → ℕ) (period : ∀ i, f (i+p) = f i) (n : ℕ) :
    prefixSum f (n+p) = prefixSum f n + prefixSum f p := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [show n+1+p = n+p+1 by omega,prefixSum,ih,period,prefixSum]
    omega

/-- Twelve steps restore the entire negative row, including its outgoing gap. -/
theorem neg_period (i : ℕ) : negRow (i+12) = negRow i := by
  simp [negRow]

/-- The positive template repeats after three steps, so its switch phase can be read
modulo three. -/
theorem pos_period (i : ℕ) : posRow (i+3) = posRow i := by
  simp [posRow]

/-- The order of the entries is the order of the remainders 0 to 11. -/
def correction (n : ℕ) : ℕ :=
  [0,0,0,3,5,9,12,13,13,14,16,16][n%12]?.getD 0

/-- Charge of the proposed minimizer. Complete turns contribute sixteen each and the
correction records the remaining dependence on length. -/
def target (n : ℕ) := 16*(n/12)+correction n

/-- Adding a full turn preserves the remainder and increases the target by sixteen. -/
theorem target_turn (n : ℕ) : target (n+12) = target n+16 := by
  unfold target correction
  rw [Nat.add_mod_right]
  omega

/-- Evaluate any additive statistic of the exact template after
the two approach rows. -/
theorem exact_turn (f : Template → ℕ) (n : ℕ) :
    prefixSum (fun i => f (exactRow i)) (n+2+12) =
      prefixSum (fun i => f (exactRow i)) (n+2) + prefixSum (fun i => f (negRow i)) 12 := by
  have eq : fromTime (fun i => f (exactRow i)) 2 = fun i => f (negRow i) := by
    funext i
    rw [fromTime,Nat.add_comm]
    rfl
  rw [show n+2+12 = 2+(n+12) by omega,show n+2 = 2+n by omega,
    prefix_split _ 2 (n+12),prefix_split _ 2 n,eq,
    period_sum _ (fun j => congrArg f (neg_period j)),Nat.add_assoc]

/-- Simultaneous induction keeps the first two rows outside every
complete turn. The inequality for the powers is exact. -/
theorem exact_totals (n : ℕ) :
    2^(gaps exactRow n) ≤ 3^n ∧ charges exactRow n = target n := by
  have first : ∀ i : Fin 14, 2^(gaps exactRow i) ≤ 3^i.val ∧
      charges exactRow i = target i := by decide +kernel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 14
    · exact first ⟨n,small⟩
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 14 ≤ n by omega)
    rw [show n = k+2+12 by omega]
    obtain ⟨le,total⟩ := ih (k+2) (by omega)
    constructor
    · unfold gaps at *
      rw [exact_turn Template.gap,pow_add,pow_add]
      exact Nat.mul_le_mul le (by decide)
    · unfold charges at *
      rw [exact_turn Template.charge,total,target_turn]
      rfl

/-- A positive lift attaining the table. The existence assertion
itself does not require the ineffective onset for optimality. -/
theorem table_lift (N K : ℕ) (pos : 0 < N) (wide : 24 ≤ K) :
    ∃ x, Excursion x N ∧ x 0%12 = 3 ∧ cost x K N = target N := by
  have inc : ∀ i < N, gaps exactRow i < gaps exactRow (i+1) :=
    fun i _ => Nat.lt_add_of_pos_right (exact_checked i).2.2.1
  obtain ⟨x,exc,p,mult,last⟩ := lift_excursion (gaps exactRow) N K rfl inc
    (fun i _ _ => (exact_totals i).1) (by omega) _ (exact_checked N).1
  have same : ∀ i < N, gaps exactRow (i+1)-gaps exactRow i = (exactRow i).gap :=
    fun _ _ => Nat.add_sub_cancel_left _ _
  exact ⟨x,exc,p.start_class rfl rfl pos mult,
    (imitation_cost p exactRow exact_checked same wide last).trans (exact_totals N).2⟩

/-- At every width the template gives an upper bound. At short widths
we truncate the observation of a lift attaining the full charge at 24. -/
theorem table_upper (N K : ℕ) (pos : 0 < N) :
    minimum N K ≤ target N := by
  obtain ⟨_,exc,_,eq⟩ := table_lift N (max K 24) pos (le_max_right _ _)
  exact (minimum_le exc K).trans ((cost_mono _ _ (le_max_left K 24)).trans_eq eq)

end Collatz.Triples
