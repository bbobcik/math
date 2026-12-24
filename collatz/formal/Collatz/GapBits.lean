module

public import Collatz.Overlap

/-! Encode each gap by that many false bits followed by true. Trailing false
bits are not a completed gap. Anchored occurrences begin at a true bit, so a
single boundary occurrence can differ from the gap-word count. -/

@[expose] public section
namespace Collatz.InverseTree

/-- Write each gap as its zeros followed by a one. -/
def gapBits : List ℕ → List Bool
  | [] => []
  | i::u => List.replicate i false ++ true :: gapBits u

/-- A run of false bits contains no true bits. -/
private theorem count_zeros (n : ℕ) : (List.replicate n false).count true = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- One true bit marks each complete gap. Trailing zeros add none. -/
theorem count_gapBits (u : List ℕ) (n : ℕ) :
    (gapBits u ++ List.replicate n false).count true = u.length := by
  induction u with
  | nil => simp [gapBits, count_zeros]
  | cons i u ih => simp [gapBits, List.count_append, ih, count_zeros]

/-- Read all complete zero-run-and-one blocks, ignoring trailing zeros. -/
private def readGaps : List Bool → List ℕ
  | [] => []
  | true::b => 0 :: readGaps b
  | false::b => match readGaps b with
    | [] => []
    | i::u => (i+1)::u

/-- A run of zeros immediately followed by one starts the next decoded gap. -/
private theorem read_block (i : ℕ) (b : List Bool) :
    readGaps (List.replicate i false ++ true::b) = i :: readGaps b := by
  induction i with
  | zero => rfl
  | succ i ih => simp [List.replicate_succ, readGaps, ih]

/-- Trailing zeros do not make a new decoded gap. -/
private theorem read_zeros (n : ℕ) : readGaps (List.replicate n false) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readGaps, ih]

/-- Decoding the complete blocks recovers the original gap list. -/
private theorem read_encoded (u : List ℕ) (n : ℕ) :
    readGaps (gapBits u ++ List.replicate n false) = u := by
  induction u with
  | nil => exact read_zeros n
  | cons i u ih => simp [gapBits, List.append_assoc, read_block, ih]

/-- The gap list is uniquely determined even when trailing zeros are present. -/
theorem gapBits_injective {u v : List ℕ} {n m : ℕ}
    (h : gapBits u ++ List.replicate n false = gapBits v ++ List.replicate m false) :
    u = v := by
  have p := congrArg readGaps h
  simpa only [read_encoded] using p

/-- Every finite bit string decomposes into complete gaps and trailing zeros. -/
theorem anchored_form (b : List Bool) :
    ∃ u : List ℕ, ∃ n : ℕ, b = gapBits u ++ List.replicate n false := by
  induction b with
  | nil => exact ⟨[], 0, rfl⟩
  | cons a b ih =>
    obtain ⟨u,n,e⟩ := ih
    cases a with
    | true =>
      refine ⟨0::u, n, ?_⟩
      simpa [gapBits] using congrArg (List.cons true) e
    | false =>
      cases u with
      | nil =>
        refine ⟨[], n+1, ?_⟩
        simpa [gapBits, List.replicate_succ] using congrArg (List.cons false) e
      | cons i u =>
        refine ⟨(i+1)::u, n, ?_⟩
        simpa [gapBits, List.replicate_succ] using congrArg (List.cons false) e

/-- Two blocks beginning with zeros and ending in one can agree as prefixes
only when their initial zero-run lengths agree. -/
private theorem block_prefix (i j : ℕ) (x y : List Bool) :
    (List.replicate i false ++ true::x <+:
      List.replicate j false ++ true::y) ↔ i = j ∧ x <+: y := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ]
  | succ i ih => cases j <;> simp [List.replicate_succ, ih]

/-- A completed block cannot be a prefix of zeros alone. -/
private theorem block_not_zeros (i n : ℕ) (x : List Bool) :
    ¬ (List.replicate i false ++ true::x <+: List.replicate n false) := by
  induction i generalizing n with
  | zero => cases n <;> simp [List.replicate_succ]
  | succ i ih => cases n <;> simp [List.replicate_succ, ih]

/-- Prefix matching of complete blocks is exactly prefix matching of gaps. -/
private theorem encoded_prefix (u v : List ℕ) (n : ℕ) :
    gapBits u <+: gapBits v ++ List.replicate n false ↔ u <+: v := by
  induction u generalizing v with
  | nil => simp [gapBits]
  | cons i u ih =>
    cases v with
    | nil => simp [gapBits, block_not_zeros]
    | cons j v => simp [gapBits, List.append_assoc, block_prefix, ih]

/-- Leading zeros cannot begin an occurrence anchored at a true bit. -/
private theorem hits_zeros (u : List Bool) (n : ℕ) (b : List Bool) :
    hits (true::u) (List.replicate n false ++ b) = hits (true::u) b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, hits_cons, ih]

/-- The suffix after the first true bit corresponds to the remaining gaps. -/
private theorem anchored_block (u : List ℕ) (i : ℕ) (b : List Bool) :
    hits (true::gapBits u) (List.replicate i false ++ true::b) =
      (if gapBits u <+: b then 1 else 0) + hits (true::gapBits u) b := by
  rw [hits_zeros, hits_cons]
  simp

/-- For a nonempty gap text, anchored matches count all but the first gap
position, plus one final match when the gap pattern is empty. -/
private theorem anchored_exact (u g : List ℕ) (i n : ℕ) :
    hits (true::gapBits u) (gapBits (i::g) ++ List.replicate n false) =
      hits u g + (if u = [] then 1 else 0) := by
  conv_lhs =>
    arg 2
    rw [gapBits, List.append_assoc, List.cons_append]
  rw [anchored_block]
  simp only [encoded_prefix]
  induction g with
  | nil =>
    have hz : hits (true::gapBits u) (List.replicate n false) = 0 := by
      simpa [hits] using hits_zeros (gapBits u) n []
    simp [gapBits, hz, hits]
  | cons j g ih =>
    conv_lhs =>
      arg 2
      arg 2
      rw [gapBits, List.append_assoc, List.cons_append]
    rw [anchored_block]
    simp only [encoded_prefix]
    rw [hits_cons]
    omega

/-- The two anchored counts differ by at most one, accounting for the edge. -/
theorem anchored_hits (u g : List ℕ) (n : ℕ) :
    hits (true::gapBits u) (gapBits g ++ List.replicate n false) ≤ hits u g + 1 ∧
    hits u g ≤ hits (true::gapBits u) (gapBits g ++ List.replicate n false) + 1 := by
  cases g with
  | nil =>
    have hz : hits (true::gapBits u) (List.replicate n false) = 0 := by
      simpa [hits] using hits_zeros (gapBits u) n []
    simp [gapBits, hits, hz]
  | cons i g =>
    rw [anchored_exact, hits_cons]
    split <;> split <;> omega

end Collatz.InverseTree
