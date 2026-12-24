---
name: math-lean
description: "Formalizes mathematical statements in Lean or checks whether Lean definitions, proofs and axiom dependencies support a manuscript claim."
---

# Check the statement before the proof

Read the relevant definitions and the exact manuscript result when one exists.
Identify the workspace, its toolchain and the modules that expose the result.
Use existing dependency pins and import conventions.

- Translate domains, quantifiers and hypotheses into the type first.
  Check implicit parameters, typeclass assumptions, coercions and the scope of each witness.
- Test boundary cases against the intended semantics.
  In natural numbers, subtraction truncates at zero and division rounds down.
  For example, if the argument uses a negative difference, cast both operands before subtracting.
- Check that the hypotheses can hold.
  If they look contradictory, try deriving a clearly false conclusion from them in private scratch.
- Keep a useful weaker lemma under its own name.
  Identify the remaining implication to the requested result.

## Verify the exported result

Check the changed modules and their importing target with the project's available verification commands.
Confirm that the target actually imports the relevant proof.
In the intended import context, use `#check` on the qualified name and inspect the declaration with `#print` when needed.
Use `#print axioms` to check transitive assumptions, including `sorryAx`.
Explain any nonstandard axiom and identify results affected by placeholders.

Report the declaration, the corresponding claim, checks performed and any part of the argument left outside the formalization.
If no Lean workspace exists, distinguish a proposed translation from a checked declaration.
