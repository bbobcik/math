---
name: math-comments
description: "Reviews explanations in retained mathematical code, including Lean proofs, calculations, generators and tests."
---

# Explain retained mathematical code

Write for a reader who knows the mathematics but may be unfamiliar with the implementation.
Apply this review to retained sources when the edits settle.
A disposable probe needs this attention if it becomes a fixture or reusable tool.

- State what a calculation establishes and how to interpret its inputs and output.
  Identify the mathematical object represented by a non-obvious data structure.
- Document conventions where they affect the result.
  For a loop over a half-open interval, explain how its bounds cover the inclusive range in the manuscript.
- Explain the invariant, choice of bound, precision requirement or reason for a non-obvious proof step.
  In Lean, use declaration documentation for mathematical meaning and short comments for changes of proof strategy.
  Skip narration of individual tactics.
- Explain what a regression example protects and why its expected value is known.
  Mark empirical observations and unproved assumptions explicitly.
- Check explanations against the final source and the relevant boundary cases.
  Update the generator for generated comments and preserve historical originals.
