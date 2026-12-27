module

public import Hits.Ending
public import Hits.Comparison

/-! # From the last measured input to the common deadline

A successful trace checks the odd quotient at each division before
discarding the spent bits. The first gap in the list belongs to
the last measured input, and is omitted from the four sums.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

private def trace (x h : ℕ) : List ℕ → Bool
  | [] => true
  | g::gs =>
    let y := (3*x+1)/2^g
    decide (g < h) && decide (3*x+1 = 2^g*y) && decide (y%2 = 1) &&
      trace y (h-g) gs

private def table : List (List ℕ) :=
  [[2,2,2,2,2,2,2,2,2,2,2],
   [2,2,2,2,2,2,2,2,2,2,4],
   [2,2,2,2,2,2,2,2,2,2,3],
   [2,2,2,2,2,2,2,2,2,2,1],
   [2,2,2,2,2,2,2,2,2,3,2],
   [1,2,2,1,2,2,1,2,2,1,2],
   [2,2,1,2,2,1,2,2,1,2,2]]

private theorem traced {p r : ℕ} (h : terminal p r = true) :
    ∃ w ∈ table, trace r 25 w = true := by
  unfold terminal at h
  split_ifs at h
  · simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have := eq_of_beq h
    subst r
    decide +kernel
  · have := eq_of_beq h
    subst r
    decide +kernel

theorem next_gap {x y r u a g h : ℕ} (eq : 3*x+1 = 2^a*y) (odd : y%2 = 1)
    (matchAt : x ≡ r [MOD 2^h]) (small : g < h)
    (ref : 3*r+1 = 2^g*u) (parity : u%2 = 1) :
    a = g ∧ y ≡ u [MOD 2^(h-g)] := by
  have e := (matchAt.mul_left 3).add_right 1
  rw [eq,ref] at e
  have m : a = g := by
    rcases lt_trichotomy a g with lt|same|gt
    · have red := e.of_dvd (pow_dvd_pow _ (by omega : a+1 ≤ h))
      have dv := (red.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_left
        (pow_dvd_pow 2 (show a+1 ≤ g from lt)) u)
      rw [pow_succ] at dv
      have := Nat.dvd_of_mul_dvd_mul_left (by positivity) dv
      omega
    · exact same
    have red := e.of_dvd (pow_dvd_pow _ (by omega : g+1 ≤ h))
    have dv := (red.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (show g+1 ≤ a from gt)) y)
    rw [pow_succ] at dv
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity) dv
    omega
  subst a
  refine ⟨rfl,Nat.ModEq.mul_left_cancel' (by positivity : 2^g ≠ (0:ℕ)) ?_⟩
  rw [← pow_add,Nat.add_sub_of_le small.le]
  exact e

private theorem sums {x s : ℕ → ℕ} {T : ℕ} (d : Diagram x s T)
    {w : List ℕ} {a r h : ℕ} (room : a+w.length ≤ T)
    (m : x a ≡ r [MOD 2^h]) (ok : trace r h w = true) (i : ℕ) (hi : i ≤ w.length) :
    s (a+i) = s a+(w.take i).sum := by
  induction w generalizing a r h i with
  | nil => simp at hi; simp [hi]
  | cons g gs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [trace,Bool.and_eq_true,decide_eq_true_eq] at ok
      simp only [List.length_cons] at room hi
      obtain ⟨⟨⟨small,ref⟩,odd⟩,rest⟩ := ok
      obtain ⟨gap,u⟩ := next_gap (d.gap a (by omega)) (d.odd (a+1) (by omega)) m small ref odd
      have v := ih (by omega : (a+1)+gs.length ≤ T) u rest i (by omega)
      have := d.rise a (by omega)
      rw [show a+i.succ = a+1+i by omega,v,List.take_succ_cons,List.sum_cons]
      omega

private theorem bounds : ∀ w ∈ table, w.length = 11 ∧
    2 ≤ (w.tail.take 1).sum ∧ 7 ≤ (w.tail.take 4).sum ∧
    12 ≤ (w.tail.take 7).sum ∧ 17 ≤ (w.tail.take 10).sum ∧
    ∀ j : Fin 10, (w.tail.take (j.val+1)).sum ≤ (w.tail.take j.val).sum+4 := by
  decide +kernel

theorem future_of_clean {x s : ℕ → ℕ} {a p : ℕ} (d : Diagram x s (a+1+10))
    (c : Clean p (x a) 30)
    (phase : p = 0 ∧ x a%64 = 1 ∨ p = 1 ∧ x a%64 = 43 ∨ p = 2 ∧ x a%64 = 33) :
    Future s (a+1) := by
  obtain ⟨w,mem,ok⟩ := traced (terminal_of_clean c phase)
  obtain ⟨len,one,four,seven,ten,all⟩ := bounds w mem
  have e := sums d (by omega : a+w.length ≤ a+1+10)
    (show x a ≡ x a%2^25 [MOD 2^25] from (Nat.mod_mod _ _).symm) ok
  have total (j : ℕ) (hj : j ≤ 10) : s (a+1+j) = s (a+1)+(w.tail.take j).sum := by
    rw [show a+1+j = a+(j+1) by omega,e _ (by omega),e 1 (by omega)]
    cases w with
    | nil => simp at len
    | cons g gs => simp [Nat.add_assoc]
  refine ⟨by rw [total 1 (by decide)]; omega,by rw [total 4 (by decide)]; omega,
    by rw [total 7 (by decide)]; omega,by rw [total 10 (by decide)]; omega,?_⟩
  intro j hj
  have b := all ⟨j,hj⟩
  simp only at b
  rw [Nat.add_assoc (a+1) j 1,total _ hj,total _ hj.le]
  simpa only [Nat.add_assoc] using Nat.add_le_add_left b (s (a+1))

end Collatz.Hits
