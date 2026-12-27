module

public import Hits.ExitTest

@[expose] public section
namespace Collatz.Hits
set_option maxHeartbeats 6000000
theorem exit0 : exitTest 0 = true := by decide +kernel
theorem exit1 : exitTest 1 = true := by decide +kernel
theorem exit2 : exitTest 2 = true := by decide +kernel
theorem exit3 : exitTest 3 = true := by decide +kernel
end Collatz.Hits
