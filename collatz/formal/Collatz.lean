module

public import Collatz.TreeStatement
public import Collatz.ExactDepth
public import Collatz.CriticalPressure

/-!
# Growth and statistics of pruned inverse trees

For the critical weighted equality case see `StationaryWords.Critical.identify`
and `tick_segment`. They concern limiting gap laws.

For exact-depth asymptotics start with `Collatz.InverseTree.exact_depth`.
See `leaf_patterns` for uniformity in the root and `extremes_iff_density`
for the criterion for Conjecture C′.

Import this module for the signed statement. Start with `Collatz.TreeStatement.level`
for the forward definition and `Collatz.TreeStatement.limits` for the two extrema.
The equivalent theorem `Collatz.TreeStatement.moving` allows a different root at each depth.

To follow the proof backwards, read `sizes_eq` for the reduction to residue classes,
then `Collatz.InverseTree.conjectureC` for the common upper and lower growth rate.
-/
