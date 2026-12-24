---
name: math-audit
description: "Checks a mathematical proof, conjectured implication or computational certificate for gaps, scope and hidden assumptions."
---

# Audit a mathematical claim

Start with the exact statement and its source location.
Spell out the domains, order of quantifiers, dependencies of witnesses and endpoint conventions.
Resolve ambiguous notation from the original definition.

## Trace the argument

- Check the boundary and smallest nontrivial cases.
  Look for empty ranges, zero denominators and hypotheses that exclude every example.
- For each consequential step, match the available hypotheses to the result invoked.
  Check the direction of implications and whether a cited lemma already depends on the claim.
- Track which quantities must be uniform.
  For example, a witness for each finite prefix may depend on the prefix length.
  A single witness for all prefixes needs a further argument.
- When a step fails, preserve the first failing case or identify the exact missing implication.
  Distinguish a counterexample to a proof step from one to the theorem.

## Check computational evidence

Record the input definition, covered range, exclusions, arithmetic model and reproducible procedure.
Check how the output implies the stated result, including any reduction from an infinite domain to finitely many cases.
For an independent check, derive a decisive quantity another way and disclose shared inputs or code.
Rerunning the same implementation tests reproducibility.

Report the strongest supported claim, its assumptions, the first unresolved step and the smallest useful test or missing lemma.
