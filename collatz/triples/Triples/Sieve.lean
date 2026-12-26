module

/-!
# A finite certificate on ten-bit cells (Sections 4 and 6)

A ten-bit cell i describes [i/1024,(i+1)/1024). Its images under
doubling and tripling have respectively two and three possible cells.
In either direction an empty square gives an actual neighbour. The
certificate records how many rounds of this test a cell survives.

The generator in verification/sieve.py is for reproducibility. Only
the two small exhaustive checks in this module are used in proofs.
They reduce by kernel computation on natural numbers.
-/

@[expose] public section
namespace Collatz.Triples.Sieve

/-- Five bits per cell, least significant field first. High zero
fields represent the forbidden interval [7/8,1). -/
def packed : Nat :=
  0x18c6318c6318c6318c63217464a4a518c63294ee294a5318c6318c2108421084210842108421084218c842108421086d6134310b84a484210b241b48294a5108421084210842114b84acc42994d41193108421084210842108421084210842108421084218c64d2cb03a1042108418c63b2e9a39084219ef2108421084290a5294a5294a5294210842108421084210842108421084210842108421084210842118c6318c6318c6318c6318c63190a52eab7416702946319aea3a10318c6318c631934f394a4ae8ae2108421084108421084210842110842108434def294a5210993e94529463194a54a4cc3988642d3408421084210842108421084210842108421084210842108421084210842108421084210842108421108421084436946210cf318e739c6318c6318c6318c6529b553dd4524d3a3186318c63265873b93218c6318c6318c6318c63210d14a4a5212fa414a7294a5318c6318c10842108421084210842108421084210842108421084210842109084210ba418cd294a518c6318c8529690318b3d24c318c6d41d92108421084210842108421084210842108421084210842108421088421084214daa2c9639084c35f12108318c642c9462e926318e739c4210842108421084210842108631e92e31884210d33d3472393118c6318c6318c6318c62108421084210842296ec294859af4a2210318c6318c6318c63294b2841f0210842108418c6318c983169a4a4842108318cca294a521084321052948b318a53a4c5399474213a

/-- The deletion round, or 26 for survivors through round 25. -/
def rank (i : Nat) : Nat := (packed >>> (5*i)) % 32

/-- A rank at most 25 needs a missing neighbour. Here we compute
the largest available rank in a given direction. -/
def forward (i d : Nat) : Nat :=
  max (rank (d*i%1024)) (max (rank ((d*i+1)%1024))
    (if d == 3 then rank ((d*i+2)%1024) else 0))

/-- To invert multiplication by d on cells, lift the target index by 0, 1024, …,
(d−1)·1024 before dividing. Take the best surviving predecessor among these lifts. -/
def backward (i d : Nat) : Nat :=
  max (rank (i/d)) (max (rank ((i+1024)/d))
    (if d == 3 then rank ((i+2048)/d) else 0))

/-- The forward implication alone is sufficient. A cell of small rank
cannot have higher or equal rank available in every direction. -/
def valid (i : Nat) : Bool :=
  (896 ≤ i || 0 < rank i) && (896 ≤ i || (26 ≤ rank i || forward i 2 < rank i || backward i 2 < rank i ||
    forward i 3 < rank i || backward i 3 < rank i))

/-- A twelve-bit word with three surviving windows straddles a
multiple of 4096 after scaling by 805, endpoints included. -/
def close (w : Nat) : Bool :=
  rank (w/4) < 26 || rank (w/2%1024) < 26 || rank (w%1024) < 26 ||
    805*w%4096 == 0 || 3291 ≤ 805*w%4096

/-- Divide the checked range into halves to keep reduction depth small. -/
def check (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => f start
  | n+1 => check f start n && check f (start + 2^n) n

/-- A successful check covers exactly the half-open interval [s,s+2^n). The two
recursive calls meet at the midpoint without losing a boundary cell. -/
theorem checked (f : Nat → Bool) (s n : Nat) (h : check f s n = true) :
    ∀ i, s ≤ i → i < s+2^n → f i = true := by
  induction n generalizing s with
  | zero =>
    intro i lo hi
    rw [show i = s by omega]
    exact h
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    intro i lo hi
    rw [Nat.pow_succ] at hi
    by_cases small : i < s+2^n
    · exact ih s h.1 i lo small
    · exact ih _ h.2 i (by omega) (by omega)

set_option maxHeartbeats 4000000 in
/-- The first certificate is local. Check the rank implication at each of the 1024
cells, without assuming that the generator found the maximal surviving set. -/
private theorem ranks_valid : check valid 0 10 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- The union of three consecutive ten-bit cells has twelve bits. Checking all 4096
words includes those whose leading bits are zero. -/
private theorem words_close : check close 0 12 = true := by decide +kernel

/-- No initial triple gives at least the first unit of rank. -/
theorem base {i : Nat} (h : i < 896) : 0 < rank i := by
  have v := checked valid 0 10 ranks_valid i (by omega) (by omega)
  simp [valid, Nat.not_le.mpr h] at v
  exact v.1

/-- An empty centre and four neighbours of rank at least k give rank
at least k+1 while k is below the terminal rank. -/
theorem improve {i k : Nat} (h : i < 896) (bound : k < 26)
    (a : k ≤ forward i 2) (b : k ≤ backward i 2)
    (c : k ≤ forward i 3) (d : k ≤ backward i 3) : k+1 ≤ rank i := by
  have v := checked valid 0 10 ranks_valid i (by omega) (by omega)
  simp [valid, Nat.not_le.mpr h] at v
  omega

/-- Endpoint form of the second exhaustive check. -/
theorem near {w : Nat} (h : w < 4096) (a : 26 ≤ rank (w/4))
    (b : 26 ≤ rank (w/2%1024)) (c : 26 ≤ rank (w%1024)) :
    805*w%4096 = 0 ∨ 3291 ≤ 805*w%4096 := by
  have v := checked close 0 12 words_close w (by omega) (by omega)
  simpa [close,Nat.not_lt.mpr a,Nat.not_lt.mpr b,Nat.not_lt.mpr c] using v

/-- A directed edge on ten-bit cells for multiplication by d. -/
def Edge (d i j : Nat) : Prop :=
  i < 1024 ∧ ∃ r < d, j = (d*i+r)%1024

/-- Forward neighbours are indexed by the carry. The reverse
neighbours are indexed by the quotient on division by 1024. -/
theorem Edge.limits {d i j : Nat} (e : Edge d i j) (small : d = 2 ∨ d = 3) :
    rank j ≤ forward i d ∧ rank i ≤ backward j d := by
  obtain ⟨hi,r,hr,rfl⟩ := e
  constructor
  · rcases small with rfl | rfl
    · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [forward] <;> omega
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp [forward] <;> omega
  · rcases small with rfl | rfl
    · have h : i = (2*i+r)%1024/2 ∨ i = ((2*i+r)%1024+1024)/2 := by omega
      simp only [backward]
      rcases h with h | h
      all_goals have := congrArg rank h; omega
    · have h : i = (3*i+r)%1024/3 ∨ i = ((3*i+r)%1024+1024)/3 ∨
          i = ((3*i+r)%1024+2048)/3 := by
        rcases (show (3*i+r)/1024 = 0 ∨ (3*i+r)/1024 = 1 ∨ (3*i+r)/1024 = 2 by omega) with q | q | q <;> omega
      simp only [backward,beq_self_eq_true,↓reduceIte]
      rcases h with h | h | h
      all_goals have := congrArg rank h; omega

end Collatz.Triples.Sieve
