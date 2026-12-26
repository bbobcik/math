# Page layout and rendered checks

## Theorem style

For the slanted setting in a new LaTeX article with amsthm, the following preserves the plain
heading gap. Adapt the environment names and counters before declaring them.

```tex
\newtheoremstyle{paperslanted}{}{}{\slshape}{}{\bfseries}{.}{5pt plus 1pt minus 1pt}{}
\theoremstyle{paperslanted}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\theoremstyle{plain}
```

Check for a distinct slanted face. Compare the article and the variable in “Choose a number \(a\)”.
Inspect the transition to the proof and any nearby equation tag.

## Repair locally

- Inspect the whole paragraph. Rephrase a tight clause before forcing breaks. Keep a short
  reference with its number, as in `Theorem~\ref{main}`. Long chains of ties can open large gaps.
- Keep a heading with useful text. Inspect both sides of a page turn. Break a long calculation
  between complete stages. In amsmath, `\displaybreak` before a row terminator can help in
  `align`. It cannot divide `split` or `aligned`.
- After changing spacing, inspect subsequent pages until the layout stabilizes. Recheck affected
  index locators even if the total page count is unchanged.

## Review a complete rendering

- Inspect crowded formulas, stranded headings, missing glyphs, running heads and page numbers
  at reading size. Test the PDF outline through unnumbered back matter.
- Index recurring symbols and named concepts. Link to definitions, account for likely synonyms
  and leave temporary variables local. Check the longest wrapped entry, repeated symbols,
  printed page numbers and linked destinations. Label a separate worked example when useful.
