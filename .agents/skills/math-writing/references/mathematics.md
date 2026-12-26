# Mathematical typography

Use the manuscript's notation and typesetting system. The examples below use LaTeX with amsmath.

## Identify what each symbol does

- Distinguish an operator, a single identifier and a product. Use built-in operators or declare a
  recurring one with `\DeclareMathOperator{\supp}{supp}`. Upright letters alone lack operator spacing.
  Use `\text{for odd }k` for words inside math. Keep descriptive subscripts upright and variable indices italic.
- Match the mark to its role. Compare `2\mid n`, `\lvert n\rvert` and `\lVert v\rVert`.
  Use `f\colon A\to B` for a map, `n\bmod p` for a remainder and `x\equiv y\pmod p` for a congruence.
- Keep sentence commas outside inline math. Separate alternatives such as `\(u\), \(v\), or~\(w\)`.
  Keep a tuple together. Use low dots in lists and centered dots between operation or relation signs.
- Inspect lookalikes in prose, scripts and labels. Test the actual font before changing notation.
  For an accented i, check whether a dotless base such as `\hat{\imath}` is needed.

## Preserve grouping

- Use a slash for a short quotient. Fence compound parts and check adjacent factors.
  Compare `(a/b)x` with `a/(bx)`. Keep a stacked fraction when the bar makes the scope clearer.
  Changing a radical to a fractional power can change branch conventions.
- Size fences to show nesting. Try `\bigl` and `\bigr` around a low inner pair. Automatic sizing can
  overreact to the limits of a sum. For tall inline formulas, try a display before shrinking the type.
- Check the lines above and below a tall radical or fraction. An invisible strut can steady adjacent
  radicals but increase line height. Suppressing dimensions can hide a collision.
- Check repeated factors and differentials at reading size. A thin space helps in `n!\,(n+1)!` and
  `f(x)\,dx`. Omit the leading space when the differential stands alone in a numerator.
  Preserve the paper's choice of d. Set units upright, as in `12\,\mathrm{km}`.
- Separate a side condition from its formula. Try `\qquad` between groups and `\quad` within one.
  If a condition governs several formulas, say so in words. Use `\substack` for multiple restrictions
  on one sum. Recheck endpoints and coverage in a piecewise definition.

## Choose a display

- Display a relation used in the next step or one whose grouping is hard to read inline.
  Align comparable steps at `&=` or `&\le`. For elimination, align terms of the same unknown
  and leave a gap for a missing term.
- Use `equation` with `split` for aligned steps sharing one number, `align` for individually
  referenced rows, `aligned` for an embedded block and `multline` for one long expression
  without a useful alignment point. Use `gather` for independent statements.
- Break a display between complete mathematical groups, usually before a relation or binary sign.
  Start a continued sum with one sign. Indent from the start of the group being continued,
  which may lie well beyond the equality. Use `{}+` to retain binary spacing at a new cell.
  Keep a genuine negative sign unary. Inline TeX normally breaks after a sign.
- Break outside a pair of fences where possible. Across alignment cells, use matching explicit sizes.
  A single `\left` and `\right` pair cannot span the cells.
- Place each label on the row it identifies. Keep tags for results the reader will revisit.
  Use `subequations` when both a family and its members need labels. Check the final tag against
  the proof mark. If the display ends a sentence, put the punctuation inside it.
