module

public import Collatz.WholePatterns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A union bound for all long pieces of an inverse trajectory. At two
cuts the suffix may start from any surviving unit. Uniform estimates
on the three pieces allow the root to change at both cuts. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Filter Real Finset
open scoped Classical

/-- At most (k+1)² pairs of integer endpoints need testing. Only valid
intervals contribute leaves. -/
theorem interval_union {w δ M : ℝ} (hw : 0 ≤ w) (hm : 0 ≤ M) (k z : ℕ)
    (P : List Bool → Prop)
    (bound : ∀ i n : ℕ, i+n ≤ k → δ*k ≤ n →
      pathMass w ((paths k z).filter (fun b => P ((b.drop i).take n))) ≤ M) :
    pathMass w ((paths k z).filter (fun b => ∃ i n : ℕ, i+n ≤ k ∧ δ*k ≤ n ∧
      P ((b.drop i).take n))) ≤ ((k:ℝ)+1)^2 * M := by
  let I := range (k+1)
  let f (i n : ℕ) := if i+n ≤ k ∧ δ*k ≤ n then
    (paths k z).filter (fun b => P ((b.drop i).take n)) else ∅
  have cap (i n) : pathMass w (f i n) ≤ M := by
    unfold f
    split
    · rename_i h; exact bound i n h.1 h.2
    simpa [pathMass] using hm
  apply (pathMass_mono hw (t := I.biUnion fun i => I.biUnion (f i)) ?_).trans
  · apply (pathMass_biUnion_le hw _ _).trans
    have le (i : ℕ) (_ : i ∈ I) : pathMass w (I.biUnion (f i)) ≤ ∑ _ ∈ I, M :=
      (pathMass_biUnion_le hw _ _).trans (sum_le_sum (fun n _ => cap i n))
    apply (sum_le_sum le).trans
    simp only [I,sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
    exact le_of_eq (by ring)
  intro b hb
  obtain ⟨hb,i,n,len,lo,ok⟩ := mem_filter.mp hb
  refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨n,mem_range.mpr (by omega),?_⟩⟩
  rw [show f i n = _ from ite_eq_left (And.intro len lo)]
  exact mem_filter.mpr ⟨hb,ok⟩

/-- Allocate the middle loss among the two exterior bounds, the cost of
choosing the cut positions, and a remaining strict exponential saving. -/
theorem segment_cost {B r c d δ : ℝ} (hd : 0 < d) (hc : 0 < c) (pay : 5*c = d*δ)
    {i n j k : ℕ} (size : i+n+j = k) (lo : δ*k ≤ n) :
    B*exp ((r+c)*i)*exp ((r-d)*n)*(B*exp ((r+c)*j)) ≤
      B^2 * exp ((r-4*c)*k) := by
  have eq : (i:ℝ)+n+j = k := by exact_mod_cast size
  have e : (r+c)*i+(r-d)*n+(r+c)*j ≤ (r-4*c)*k := by
    linarith [congrArg (fun x : ℝ => (r+c)*x) eq,congrArg (fun x : ℝ => x*k) pay,
      mul_le_mul_of_nonneg_left lo hd.le,mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (sq_nonneg B))
  rw [exp_add,exp_add]
  exact le_of_eq (by ring)

/-- A penalty on whole paths implies a penalty for the event that *some*
interval of at least the prescribed proportional length fails the test. -/
theorem long_windows {D : Tilt} {δ : ℝ} (hd : 0 < δ) (P : List Bool → Prop)
    (rare : RarePaths D D.t (fun _ => P)) :
    RarePaths D D.t (fun k b => ∃ i n : ℕ, i+n ≤ k ∧ δ*k ≤ n ∧ P ((b.drop i).take n)) := by
  obtain ⟨d,pos,h⟩ := rare
  obtain ⟨N,mid⟩ := eventually_atTop.1 h
  let c := d*δ/5
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,hB,outer⟩ := weighted_all_upper D hc
  have late : Tendsto (fun k : ℕ => δ*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  refine ⟨c,hc,?_⟩
  filter_upwards [late.eventually (eventually_ge_atTop (N:ℝ)),Growth.linearCost hc,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B^2))] with k big cost high z hz
  have bound (i n : ℕ) (len : i+n ≤ k) (lo : δ*k ≤ n) :
      pathMass D.w ((paths k z).filter (fun b => P ((b.drop i).take n))) ≤
        B^2 * exp ((D.t-4*c)*k) := by
    let j := k-(i+n)
    have cut : i+n+j = k := by unfold j; omega
    have le : N ≤ n := Nat.cast_le.mp (big.trans lo)
    have est := middle_mass D.pos.le (by positivity) (exp_pos _).le (by positivity)
      i n j z hz P (outer i z hz) (mid n le) (outer j)
    rw [cut] at est
    exact est.trans (segment_cost pos hc (by unfold c; ring) cut lo)
  apply (interval_union D.pos.le (by positivity) k z P bound).trans
  have const : B^2 ≤ exp (c*k) := high.trans (by linarith)
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) cost 2)
    (mul_le_mul_of_nonneg_right const (exp_pos _).le) (by positivity) (by positivity)).trans
  rw [sq,← exp_add,← exp_add,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

/-- The full numerator estimate for the weighted sampling experiment. -/
theorem rare_intervals (D : Tilt) (u : List Bool) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 →
      pathMass D.w (exceptions u D.p ε δ k z) ≤ exp ((D.t-c)*k) :=
  long_windows hd _ (rare_frequency D u he)

end Collatz.InverseTree
