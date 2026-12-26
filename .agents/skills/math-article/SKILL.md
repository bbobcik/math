---
name: math-article
description: "Applies this repository’s conventions when planning, drafting or reviewing a preprint, including article structure, series typography, binary digits and companion consistency."
---

# Article conventions

Apply only the conventions relevant to the edit. Respect venue requirements and agreed exceptions.
Use these defaults for new papers. Preserve the design of existing papers during local revisions.

## Plan the argument

- Before typesetting a new article, settle the contribution and annotated outline with the author.
  Identify each section’s purpose, dependencies, illustrations and deferred details. Reuse prior decisions.
- Write in English for a general research mathematician. Keep the tone modest and precise.
  Avoid questions as titles or paragraph openings. Explain the object before offering an analogy.
- Inventory terms and symbols. Reconcile synonyms with the closest sources and any formalization.
  For pruned Collatz trees, prefer Applegate–Lagarias terminology where it applies.
  Define unfamiliar terms before use or link explicitly to the later definition.

## Order the paper

1. Give a concise abstract, then a numbered Introduction. Omit a printed table of contents.
   Introduce the problem and conventions through an early worked example. Put its figure beside it.
   State the advance against specific earlier results. Explain the main reduction and give both a
   short conceptual route and a route through the complete proof.
2. Present the reduction before its machinery. Keep the argument understandable without a proof
   assistant. Put technical supplements in appendices. For formalized results, map statements to
   precise declarations in a verification section. Link to fixed revisions and distinguish any
   remaining computational or informal steps.
3. End the main text with a separate Conclusion. Return to the example, explain the implications
   and limits, and identify questions left open.
4. Follow any appendices with References and a linked Terminology and notation index.
   Include tagged proof sources for cited papers in the series where available. Check the index
   against the text in both directions. Include recurring operators such as \(\nu_2\), even when
   familiar. Link each entry to its definition and verify the printed page.

For substantial AI work, close the Introduction with **Use of generative AI**, linked to
**Author’s statement on the use of generative AI** at the end of the Conclusion. Describe actual
direction, mathematical work, computation, formalization, drafting, review and author responsibility.
Verify tool and model credits for this paper. Adapt the disclosure to each companion.

## Set and check the reader’s copy

- For the Collatz series, borrow the layout from `collatz/uniform-limits/paper/uniform-limits.tex`.
  Set the new article’s title, running heads and PDF metadata. Remove inherited proof links
  and revision pins. Verify each replacement against the cited file and declaration.
  Use 10 pt A4 `article`, 144 × 241 mm including head and foot, 1.10 line spread, alternating short
  title and author heads, teal links (`#215763`), source-drawn TikZ figures and section-based
  numbering for results and equations.
- In new papers set theorem and lemma prose in slanted roman, variables in math italic and
  proofs in the usual style. Check the actual face when adapting an older preamble.
- For literal bits or base-two expansions, use [binary notation](references/binary.md).
- Keep title, author spelling, contact and version consistent. Share `paper/version.tex` with the
  companions. Preserve their own layouts and audiences. The illustrated synopsis explains the
  mechanism to undergraduate IT students in about 5–8 pages. Ground the short research story
  in dated evidence. Distinguish later teaching examples from actual discoveries.
- On a full review, inspect every rendered page. Follow the disclosure and index links.
  Check the PDF outline through the unnumbered References and Terminology and notation entries.
