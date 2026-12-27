module

public import Hits.Turns
import Mathlib.Tactic.Linarith

/-! # The sharpness direction of Theorem 1.2 -/

@[expose] public section
namespace Collatz.Hits
open Triples

private theorem pieces (n : ℕ) (hn : 500 ≤ n) :
    ∃ b c v : ℕ, 2 ≤ b ∧ c ≤ 1 ∧ n = b+3*c+3*v+2 ∧ clock n = n+c+2*v+1 := by
  obtain ⟨l,u⟩ := region (by omega : 0 < n)
  unfold rho at l u
  have large : n+1 ≤ clock n := by
    have low : (500:ℝ) ≤ n := by exact_mod_cast hn
    have w := mul_lt_mul_of_pos_right slope_range.1 (show (0:ℝ) < n by linarith)
    exact_mod_cast (show (n:ℝ)+1 ≤ clock n by linarith)
  have small : 100*clock n < 159*n := by
    have w := mul_lt_mul_of_pos_right slope_range.2 (by positivity : (0:ℝ) < n)
    exact_mod_cast (show 100*(clock n:ℝ) < 159*n by linarith)
  let v := (clock n-n-1)/2
  let c := (clock n-n-1)%2
  exact ⟨n-(3*c+3*v+2),c,v,by unfold c v; omega,by unfold c; omega,
    by unfold c v; omega,by unfold c v; omega⟩

/-- The last complete-turn boundary before the fall controls
every earlier boundary, because each turn multiplies by 27/32. -/
private theorem before {b c T : ℕ} (hc : c ≤ 1) (room : b+3*c+3 ≤ T)
    (margin : (schedule b c T : ℝ)-Triples.slope*T < 5-3*Triples.slope)
    (endTurn : ∃ w, T = b+3*c+3*w) :
    ∀ i < T, (schedule b c i : ℝ) ≤ Triples.slope*i := by
  intro i hi
  obtain ⟨w,hw⟩ := endTurn
  by_cases early : i < b+3*c
  · have h : 2*schedule b c i ≤ 3*i := by unfold schedule; split_ifs; omega
    have r : 2*(schedule b c i:ℝ) ≤ 3*i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right slope_range.1.le (Nat.cast_nonneg (α := ℝ) i)]
  by_cases near : T ≤ i+2
  · rcases (show i+1 = T ∨ i+2 = T by omega) with e|e
    · have h : schedule b c i+2 = schedule b c T := by unfold schedule; split_ifs <;> omega
      have h' : (schedule b c i:ℝ)+2 = schedule b c T := by exact_mod_cast h
      have e' : (i:ℝ)+1 = T := by exact_mod_cast e
      rw [← e'] at margin
      linarith [slope_range.1]
    have h : schedule b c i+4 = schedule b c T := by unfold schedule; split_ifs <;> omega
    have h' : (schedule b c i:ℝ)+4 = schedule b c T := by exact_mod_cast h
    have e' : (i:ℝ)+2 = T := by exact_mod_cast e
    rw [← e'] at margin
    linarith [slope_range.1]
  have h : 3*schedule b c i+5*T ≤ 3*schedule b c T+5*i := by unfold schedule; split_ifs <;> omega
  have r : 3*(schedule b c i:ℝ)+5*T ≤ 3*(schedule b c T:ℝ)+5*i := by exact_mod_cast h
  have gap : (i:ℝ)+3 ≤ T := by exact_mod_cast (show i+3 ≤ T by omega)
  linarith [mul_le_mul_of_nonneg_left gap (show 0 ≤ 5-3*Triples.slope by linarith [slope_range.2])]

/-- An arbitrarily large witness at the specified length and width.
The exact division budget is part of the certificate. -/
def Realizes (n K M D : ℕ) :=
  ∃ x s, Fall x (n+D) ∧ Diagram x s (n+D) ∧ s 0 = 0 ∧ s n = clock n ∧
    M < x 0 ∧ x 0 % 12 = 3 ∧ count x K n = target n

private theorem later {n K : ℕ} (hn : 500 ≤ n) (wide : 11 ≤ K) (M r : ℕ)
    (lower : (2:ℝ)+5*r-Triples.slope*(1+3*r)-rho n < 5-3*Triples.slope)
    (upper : rho n < (2:ℝ)+5*r-Triples.slope*(1+3*r)) :
    Realizes n K M (1+3*r) := by
  obtain ⟨b,c,v,hb,hc,len,clk⟩ := pieces n hn
  let T := n+(1+3*r)
  have size : T = b+3*c+3*(v+r+1) := by unfold T; omega
  have endSum : schedule b c T = clock n+2+5*r := by unfold schedule; split_ifs <;> omega
  have difference : (schedule b c T:ℝ)-Triples.slope*T =
      2+5*r-Triples.slope*(1+3*r)-rho n := by
    rw [endSum]
    unfold rho T
    push_cast
    ring
  have zero : schedule b c 0 = 0 := by unfold schedule; split_ifs <;> omega
  have one : schedule b c 1 = 1 := by unfold schedule; split_ifs <;> omega
  obtain ⟨x,fall,p,big,mult,last⟩ := fallLift (schedule b c) T K M zero one (by omega)
    (fun i _ => increasing hc i) (before hc (by omega) (difference.trans_lt lower) ⟨_,size⟩)
    (by linarith) (by omega) 3703 (by decide)
  have h := turns_count p hc v (v+r+1) (by omega) size wide (terminalRow last)
  rw [← len] at h
  exact ⟨x,_,fall,p,zero,by unfold schedule; split_ifs <;> omega,big,mult,
    by have := split_clock (by omega : 0 < n); omega⟩

private theorem immediate {n K : ℕ} (hn : 500 ≤ n) (wide : 11 ≤ K) (M : ℕ)
    (low : rho n < delta) : Realizes n K M 1 := by
  let a := target n+1
  have split := split_clock (by omega : 0 < n)
  obtain ⟨b,c,v,_,_,_,clk⟩ := pieces n hn
  have le : a ≤ n := by unfold a; omega
  have zero : budget a 0 = 0 := by simp [budget]
  have one : budget a 1 = 1 := by simp [budget,a]
  have endSum : budget a (n+1) = clock n+2 := by unfold budget a; omega
  have loss : Triples.slope*(n+1:ℕ) < (budget a (n+1):ℝ) := by
    rw [endSum]
    push_cast
    unfold delta rho at low
    linarith
  have bound : (2-Triples.slope)*n ≤ (a:ℝ) := by
    unfold a target
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  obtain ⟨x,fall,p,big,mult,last⟩ := fallLift (budget a) (n+1) K M zero one (by omega)
    (fun i _ => by unfold budget; omega)
    (fun i h => (power_compare _ _).mp (prefixSlope bound (by omega))) loss (by omega)
    805 (by decide)
  have tail : x n ≡ 1 [MOD 2^K] := by
    have e := p.gap n (by omega)
    rw [show budget a (n+1)-budget a n = 2 by unfold budget; omega] at e
    apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow_left K)
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    rw [e]
    exact (residue last).mul_left 4
  have initial : Diagram x (budget a) n :=
    ⟨fun i h => p.odd i (by omega),fun i j h l => p.mono i j h (by omega),
      fun i h => p.rise i (by omega),fun i h => p.step i (by omega)⟩
  exact ⟨x,_,fall,p,zero,by unfold budget a; omega,big,mult,switch_count initial (by omega) le tail⟩

/-- All four deadlines occur as first falls at the stated hit count,
for each requested width and above every prescribed starting bound. -/
theorem sharp (n K M : ℕ) (hn : 500 ≤ n) (wide : 11 ≤ K) :
    Realizes n K M (deadline n) := by
  rcases records (by omega : 0 < n) with ⟨e,h⟩|⟨e,l,u⟩|⟨e,l,u⟩|⟨e,l,u⟩
  · rw [e]; exact immediate hn wide M h
  · rw [e]
    unfold delta at l u
    exact later hn wide M 1 (by norm_num; linarith) (by norm_num; linarith)
  · rw [e]
    unfold delta at l u
    exact later hn wide M 2 (by norm_num; linarith) (by norm_num; linarith)
  · rw [e]
    unfold delta at l u
    exact later hn wide M 3 (by norm_num; linarith) (by norm_num; linarith)

end Collatz.Hits
