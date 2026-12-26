# Binary notation

Style the digits by meaning. Use upright monospace in dark rust (`#943E1B`) for literal bits,
words and binary expansions, including a single digit in prose, formulas, tables, captions and
diagrams. Keep titles and headings black, still monospace. Use plain digits in PDF metadata
and bookmarks. Keep punctuation and plural endings outside the word.

Pair decimal and binary forms when introducing an example. State the reading direction and
window width when they matter. Preserve leading zeros. The lowest four bits of \(23\) are
`\bits{0111}`, while its full expansion is `\bits{10111}`. Use ordinary math type for counts,
indices, exponents, coefficients and values such as the zero in \(i\ge0\).

Share the macros across the paper and companions, for example in `paper/bits.tex`.
With xcolor and amsmath use

```tex
\definecolor{binary}{HTML}{943E1B}
\newcommand{\titlebits}[1]{\textcolor{black}{\textnormal{\ttfamily #1}}}
\newcommand{\bits}[1]{\textcolor{binary}{\textnormal{\ttfamily #1}}}
```

With hyperref, supply a plain bookmark string.

```tex
\section{Counting \texorpdfstring{\titlebits{111}}{111}s}
The map \(n\mapsto(3n+1)/2\) sends \(15\) to \(23\).
Writing the units bit on the right gives
\[
  15\,(\bits{1111})\longrightarrow 23\,(\bits{10111}).
\]
The four low bits change from \bits{1111} to \bits{0111}.
Counting overlaps, the number of copies of \bits{111} falls from two to one.
```
