import Hits.Recovery

open Collatz.Hits

/-- Run the Boolean hypothesis of recovery_bound. No proof term
is built by this executable. -/
def main : IO Unit := do
  unless recoveries 1358936 do throw (IO.userError "failed recovery test")
  IO.println "All 1358936 starts passed the recovery test."
