module

public import Hits.Tail

/-! # Kernel checks for the two small ranges

Separate declarations bound the memory needed for reduction.
The blocks cover all odd entries below 18000 and all odd starts
up to 3077 respectively. -/

@[expose] public section
namespace Collatz.Hits

set_option maxHeartbeats 4000000

private theorem t0 : Covered 0 250 := cover (by decide +kernel)
private theorem t1 : Covered 250 250 := cover (by decide +kernel)
private theorem t2 : Covered 500 250 := cover (by decide +kernel)
private theorem t3 : Covered 750 250 := cover (by decide +kernel)
private theorem t4 : Covered 1000 250 := cover (by decide +kernel)
private theorem t5 : Covered 1250 250 := cover (by decide +kernel)
private theorem t6 : Covered 1500 250 := cover (by decide +kernel)
private theorem t7 : Covered 1750 250 := cover (by decide +kernel)
private theorem t8 : Covered 2000 250 := cover (by decide +kernel)
private theorem t9 : Covered 2250 250 := cover (by decide +kernel)
private theorem t10 : Covered 2500 250 := cover (by decide +kernel)
private theorem t11 : Covered 2750 250 := cover (by decide +kernel)
private theorem t12 : Covered 3000 250 := cover (by decide +kernel)
private theorem t13 : Covered 3250 250 := cover (by decide +kernel)
private theorem t14 : Covered 3500 250 := cover (by decide +kernel)
private theorem t15 : Covered 3750 250 := cover (by decide +kernel)
private theorem t16 : Covered 4000 250 := cover (by decide +kernel)
private theorem t17 : Covered 4250 250 := cover (by decide +kernel)
private theorem t18 : Covered 4500 250 := cover (by decide +kernel)
private theorem t19 : Covered 4750 250 := cover (by decide +kernel)
private theorem t20 : Covered 5000 250 := cover (by decide +kernel)
private theorem t21 : Covered 5250 250 := cover (by decide +kernel)
private theorem t22 : Covered 5500 250 := cover (by decide +kernel)
private theorem t23 : Covered 5750 250 := cover (by decide +kernel)
private theorem t24 : Covered 6000 250 := cover (by decide +kernel)
private theorem t25 : Covered 6250 250 := cover (by decide +kernel)
private theorem t26 : Covered 6500 250 := cover (by decide +kernel)
private theorem t27 : Covered 6750 250 := cover (by decide +kernel)
private theorem t28 : Covered 7000 250 := cover (by decide +kernel)
private theorem t29 : Covered 7250 250 := cover (by decide +kernel)
private theorem t30 : Covered 7500 250 := cover (by decide +kernel)
private theorem t31 : Covered 7750 250 := cover (by decide +kernel)
private theorem t32 : Covered 8000 250 := cover (by decide +kernel)
private theorem t33 : Covered 8250 250 := cover (by decide +kernel)
private theorem t34 : Covered 8500 250 := cover (by decide +kernel)
private theorem t35 : Covered 8750 250 := cover (by decide +kernel)
theorem tail_coverage : Covered 0 9000 :=
  merge t0 (merge t1 (merge t2 (merge t3 (merge t4 (merge t5 (merge t6 (merge t7 (merge t8 (merge t9 (merge t10 (merge t11 (merge t12 (merge t13 (merge t14 (merge t15 (merge t16 (merge t17 (merge t18 (merge t19 (merge t20 (merge t21 (merge t22 (merge t23 (merge t24 (merge t25 (merge t26 (merge t27 (merge t28 (merge t29 (merge t30 (merge t31 (merge t32 (merge t33 (merge t34 (t35)))))))))))))))))))))))))))))))))))

def block (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => recover (2*(a+i)+3) 163 (2*(a+i)+3) 0 && block a i

theorem append_block (a n : ℕ) (first : recoveries a = true)
    (next : block a n = true) : recoveries (a+n) = true := by
  induction n with
  | zero => exact first
  | succ n ih =>
    rw [block,Bool.and_eq_true] at next
    rw [← Nat.add_assoc,recoveries,Bool.and_eq_true]
    exact ⟨next.1,ih next.2⟩

private theorem b0 : block 0 128 = true := by decide +kernel
private theorem b1 : block 128 128 = true := by decide +kernel
private theorem b2 : block 256 128 = true := by decide +kernel
private theorem b3 : block 384 128 = true := by decide +kernel
private theorem b4 : block 512 128 = true := by decide +kernel
private theorem b5 : block 640 128 = true := by decide +kernel
private theorem b6 : block 768 128 = true := by decide +kernel
private theorem b7 : block 896 128 = true := by decide +kernel
private theorem b8 : block 1024 128 = true := by decide +kernel
private theorem b9 : block 1152 128 = true := by decide +kernel
private theorem b10 : block 1280 128 = true := by decide +kernel
private theorem b11 : block 1408 130 = true := by decide +kernel
theorem recovery_coverage : recoveries 1538 = true :=
  append_block 1408 130 (append_block 1280 128 (append_block 1152 128 (append_block 1024 128 (append_block 896 128 (append_block 768 128 (append_block 640 128 (append_block 512 128 (append_block 384 128 (append_block 256 128 (append_block 128 128 (append_block 0 128 (rfl) b0) b1) b2) b3) b4) b5) b6) b7) b8) b9) b10) b11

end Collatz.Hits
