# Sources for mathematical writing and typography

[Editions and coverage](#editions-and-coverage) · [File fingerprints](#file-fingerprints)

[Exposition](catalogue/exposition.md) · [Mathematical typography](catalogue/mathematics.md) · [Page design and trials](catalogue/page.md) · [Typesetting specimens](specimens.tex)

E identifies decisions about exposition, M mathematical typography and P page design. Locate the row by its identifier in the relevant catalogue. The evidence column records a statement, mechanism or example. The last column is an editorial interpretation. A source may support one part of a decision without supplying the rest.

Give Knuth first consideration on typographic questions. A single input example shows a possible treatment. It cannot establish an injunction or the author's intention. For a submission distinguish a binding venue requirement from a general typographic argument. Retain the author's established conventions where equally sound alternatives exist.

## Editions and coverage

The first pass identifies chapters or portions with a bearing on English research papers. The second compares selected passages. The ranges below identify what to revisit and why other material was set aside. They describe a selective reading, not verification of every line. Use printed pages unless a PDF page is specified. The physical page count includes covers. For 01 count newline-delimited lines starting at one, keeping form feeds within a line.

### 01 · Donald E. Knuth, The TeXbook

[CTAN record](https://ctan.org/pkg/texbook) · [TeX input](https://mirrors.mit.edu/CTAN/systems/knuth/dist/tex/texbook.tex) · English, 23rd printing, February 2021.

**Reading map.** All 27 chapters and appendices A–J were screened in the 28,175-line source. The comparisons use selected passages of prose, worked answers and examples. The source notice at L1–8 addresses use of the file. The study involved no typesetting or redistribution of the book. The [publisher's contents](https://www.informit.com/store/computers-typesetting-volume-a-the-texbook-9780137494170) give the printed starting pages. Use line numbers for the edition identified below.

| Part | Source lines | What to look for |
|---|---|---|
| Preface and chs. 1–3 | 1–934 | The distinction between ordinary typing and print. Dashes, quotation marks, ligatures and source conventions. Separate input shortcuts from their appearance. |
| Chs. 4–6 | 935–2201 | Theorem prose, italic correction, optical sizes, groups, narrow measures and the difference between exposing a defect and suppressing a warning. |
| Chs. 7–13 | 2202–5308 | Consult chs. 9–12 on font dependence, relative units, boxes, punctuation and baseline spacing. The token reader and mode transitions mainly explain mechanisms. |
| Chs. 14–15 | 5309–7740 | Ties that depend on meaning, ragged measures, paragraph length, emergency stretch, page flexibility, headings and notes. Plain TeX penalties are implementation evidence. |
| Chs. 16–17 | 7741–9736 | Similar glyphs, mathematical roles, scripts, nested division, limits, roots and the visual extent of fences. Font coding is secondary. |
| Ch. 18 | 9737–11260 | Read punctuation, operators, spacing, dots, breaks, sets, matrices and vertical corrections with the worked challenges. L11216–11233 gives the rationale for retaining specimens and reconsidering notation. |
| Ch. 19 | 11261–12096 | Separate the scope of clauses, numbering and alignment from the choice of a break. At L11967–12033 compare an inner continuation with a long left side. L12069–12094 quotes other writers. |
| Chs. 20–23 | 12097–16581 | Recurring notation, alignment, table headings, mixed precision and section changes in running heads. Macro expansion, box registers and output routines rarely carry a house preference. |
| Chs. 24–27 | 16582–18872 | Treat the three mode summaries as technical references. Ch. 27 explains how to proofread and isolate a defect after a successful run. |
| Appendices A–C | 18873–20763 | A loads the collected answers. Locate each answer after its exercise in the chapter source. B shows plain TeX's defaults. C concerns character coding. |
| Appendices D–E | 20764–24122 | Compare workarounds with real glyphs. Examine the sample pages, the designer's decisions, running heads, spacing at different sizes and the limits of an automatically collected index. |
| Appendices F–H | 24123–25724 | F compares available glyphs. G explains why a leading sign changes class. H distinguishes linguistic judgment from automatic hyphenation and deliberately exaggerates breaks at L25464–25471. |
| Appendices I–J | 25725–28175 | I distinguishes definitions from illustrative uses. J gives community information. |

**Catalogue entries** — E09, E12, E26, E36, M01–M03, M05, M07–M11, M13–M14, M16, M18, M20, M22–M32, M35–M46, P03–P07, P09–P12, P22–P24, P27, P36–P48.

**How to weigh the evidence.** Knuth's advice on avoiding crowded nested fractions (L8447–8475) carries a qualification about preserving grouping. His preference for a slanted theorem face is explicitly debatable (L969–976). The common indent in this particular book belongs to Herb Caswell's design (L23364–23376). The remarks on excessive displays at L12084–12094 are Ellen Swanson's. Preserve these distinctions when adapting examples to LaTeX.

### 02 · Petr Olšák, TeXbook naruby

[Author and errata](https://petr.olsak.net/tbn.html) · [Czech original](https://petr.olsak.net/ftp/olsak/tbn/tbn.pdf) · Konvoj, 2nd edition, 2001, 467 PDF pages.

Part A §§3.6–3.7, 4.2–4.3, 5.1–5.2, 5.5–5.6 and 6.1, 6.4–6.6, 6.9 explain box dimensions, alignment, spacing, displays and breaks (M01, M03, M10–M11, M13–M14, M19–M20, M28–M29, P03–P04, P09, P21, P26). The example list on pp. 459–461 helps find cases outside chapter headings. Input processors, font inventories, Czech hyphenation, output routines, device formats and the Part B dictionaries remain technical references. The example on pp. 160–161 is language-specific.

### 03 · T. W. Chaundy, P. R. Barrett and Charles Batey, The Printing of Mathematics

[Oxford University Press, 1954](https://gwern.net/doc/design/typography/1954-chaundy-theprintingofmathematics.pdf) · English, 117 PDF pages, third-party scan.

Part II §§1–16 and Part III pp. 74–85 supply comparisons for E27, E34, M12, M15–M17, M21–M22, M26, M30, M32, P09, P10, P12 and P27. Part I explains production costs. Leave type inventories, handwriting, physical corrections, offprints and the appendices in their historical setting. Inspect the scan itself for signs and spacing. For example, printed p. 81 is PDF page 92.

### 04 · Peter Wilson, A Few Notes on Book Design

[The Herries Press, 14 September 2018 revision](https://mirrors.mit.edu/CTAN/info/memdesign/memdesign.pdf) · English, 139 PDF pages.

Ch. 3 §§3.2–3.6, ch. 4 §4.3.5 and ch. 5 §§5.1, 5.4–5.10 inform M09 and P01–P02, P04, P06–P09, P11, P15, P22, P24 and P26. History, signatures, trim, facing-page geometry, decorative openings, drama, specimen alphabets and notes give book context. Imposing them wholesale would change the article format.

### 05 · American Mathematical Society, AMS Author Handbook, Journal Classes

[September 2017](https://mirrors.mit.edu/CTAN/info/amscls-doc/Author_Handbook_Journals.pdf) · English, 32 PDF pages.

Ch. 2 §§3–7 and ch. 3 §§4, 7–13 inform E04–E05, E16, E23, E26, E32, M04, M27, M33, P11, P14–P16, P18 and P27. Consult ch. 1, the checklists, permissions, delivery and support sections only for the relevant production context. Ch. 2 §5.6 points to Swanson for breaks and to the AMS guide for structures. That is a referral, not independent evidence for a particular break.

### 06 · Society for Industrial and Applied Mathematics, Style Manual for Journals and Books

[SIAM, 2019](https://epubs.siam.org/pb-assets/files/SIAM_STYLE_GUIDE_2019.pdf) · English, 122 PDF pages.

Chs. 1–6, 8, 12–16 supply the editorial comparisons in E04–E05, E21–E22, E24, E33, M22–M24, M29, P08, P10, P15, P22–P23 and P25. Treat procedural detail, algorithms, list variants, appendices, errata, publisher directories and abbreviation lists as house practice. §1.5 credits AMS advice. §12.4.3 refers to Swanson, also cited by 05.

### 07 · Sue Rodd and Ola Törnkvist, Journals of the London Mathematical Society

[House style and instructions for copy-editors and typesetters](https://www.lms.ac.uk/sites/lms.ac.uk/files/Publications/LMSHouseStyle.pdf) · English, 34 PDF pages. The sample header says 2009, while the production note says 5 November 2007. Identify this file by its fingerprint.

Parts I–III §§3–4, 6.1–6.13 and 7.1–7.7 inform E03, E05, E14, E21, E24, E33, M02, M05, M15–M16, M21, M24, M27, M30–M31, M34, P03, P06, P08, P17, P22 and P25. Exclude staff workflow, postal and special-paper formats, spelling lists, appendix templates and index from general rules.

### 08 · Donald E. Knuth, Tracy L. Larrabee and Paul M. Roberts, Mathematical Writing

[Stanford report](https://jmlr.csail.mit.edu/reviewing-papers/knuth_mathematical_writing.pdf) · English, 1987 course, 119 PDF pages through §43. The [1989 book and errata](https://www-cs-faculty.stanford.edu/~knuth/klr.html) have their own pagination.

Use the minicourse and worked revisions (§§1–5), proof sheets and refereeing (§§14–17), graphics and index exercises (§§18–21), guest discussions and revision examples (§§31–34, 37, 40, 42). See E06–E07, E09–E13, E15–E16, E18–E20, E27–E32, E34–E35, M17, M21–M22, P12–P13 and P19. Publishing anecdotes, software manuals, literary exercises, economics and quotations supply context rather than a second rulebook. Attribute guest views separately.

### 09 · Paul R. Halmos, How to Write Mathematics

[Journal record](https://doi.org/10.5169/seals-43857) · [Journal scan](https://www.stat.cmu.edu/~brian/rm/764-2016/mathematical%20proofs/Halmos%20-%20How%20to%20Write%20Mathematics.pdf) · English, L'Enseignement Mathématique 16 (1970), 31 PDF pages including archive information.

Use §§2–7, 9–16 and 18–19 for E01–E02, E07–E12, E14–E15, E24–E25, E30, E35, M26 and M33. §§0–1, 8, 17 and 20 frame the essay's personal standpoint, English and broad philosophy. Verify symbols from the scan. The essay and Halmos's visit in 08 §42 share an author.

### 10 · Igor Pak, How to Write a Clear Math Paper

[Journal record](https://scholarship.claremont.edu/jhm/vol8/iss1/14/) · [Author manuscript](https://www.math.ucla.edu/~pak/papers/how-to-write1.pdf) · English, 2018, 18 PDF pages in this copy.

§§1, 3–5 and 6.1 inform E01–E04, E06, E08–E09, E22–E23, E25–E26, M11 and P16. §2 and the bibliography are further reading. Set aside promotion and republication in §§6.2–6.3. Treat numeric sizing and length suggestions as personal preferences.

### 11 · Leslie Lamport, How to Write a 21st Century Proof

[Author's revision of 15 January 2012](https://lamport.azurewebsites.net/pubs/proof.pdf) · English, 28 PDF pages.

§§2–4 and 6–7 and the worked appendix inform E17–E20 and E29. The motivation, experience report and language-specific syntax give context. Do not infer that a particular proof language or a visible hierarchy is necessary for every paper.

### 12 · Michael Downes, updated by Barbara Beeton, Short Math Guide for LaTeX

[AMS v2.0, 22 December 2017](https://mirrors.mit.edu/CTAN/info/short-math-guide/short-math-guide.pdf) · English, 21 PDF pages.

§§2–8 supply M01, M03, M05–M08, M12–M13, M16–M18, M20 and M26. The introduction, symbol inventories, style switches in §9 and further reading primarily support lookup. This is a practical introduction to much of 13.

### 13 · AMS and the LaTeX Project, User's Guide for the amsmath Package

[Guide v2.1, revised 18 February 2020](https://mirrors.mit.edu/CTAN/macros/latex/required/amsmath/amsldoc.pdf) · English, 44 PDF pages.

§§2–7, 9 and 10.2 supply M02–M05, M07–M08, M12–M14, M16–M20, M24–M28, M31–M32, M34 and P05. Introduction, commutative diagram syntax, remaining diagnostics, compatibility, migration and index are implementation support. Check installed behavior before adopting a workaround.

### 14 · Simon Fear, Publication Quality Tables in LaTeX

[booktabs v1.61803398, January 2020](https://mirrors.mit.edu/CTAN/macros/latex/contrib/booktabs/booktabs.pdf) · English, 18 PDF pages.

§§1–4 inform P21–P24. Long tables, color support, command summary, acknowledgments and implementation in §§5–9 concern special environments and internals. The formal-table guidance does not cover every tabular arrangement.

### 15 · Till Tantau, Guidelines on Graphics

[PGF/TikZ manual v3.1.12](https://pgf-tikz.github.io/pgf/pgfmanual.pdf) · English, §7 only, PDF pages 95–101. [HTML rendering](https://tikz.dev/guidelines).

§§7.1–7.7 contribute to P13–P14 and P16–P20. The planning estimates concern illustration effort. The drawing workflow, caption, label, plot and contrast advice transfer to articles. Installation begins in the following part.

### 16 · Edward Tufte, selected ET Notebooks

Supplement to the fifteen texts. The letters identify passages on the author's website. Use Tufte's own text and examples, including identified replies. Contributions by readers have separate authorship. The examples below support comparisons in articles. They do not establish a page style or amount to a reading of Tufte's four books.

- **A** · [Analytical design and human factors](https://www.edwardtufte.com/notebook/analytical-design-and-human-factors/), Tufte's reply of 27 November 2002, opening paragraphs on reasoning about evidence (P28).
- **B** · [Slopegraphs for comparing gradients](https://www.edwardtufte.com/notebook/slopegraphs-for-comparing-gradients-slopegraph-theory-and-practice/), first example and reply to Jose Silva about the complementary table (P29).
- **C** · [Sparkline theory and practice](https://www.edwardtufte.com/notebook/sparkline-theory-and-practice-edward-tufte/), stacked clinical measurements, aspect ratio and successive merge-sort states (P30–P31, P35).
- **D** · [Sparklines history](https://www.edwardtufte.com/notebook/sparklines-history-by-tufte-1324-to-now/), introductory examples of discrete data and surrounding numbers, then the account of reducing graphics (P31, P34–P35).
- **E** · [Overlapping data graphics to make comparisons](https://www.edwardtufte.com/notebook/overlapping-data-graphics-to-make-comparisons/), opening comparison of ten series (P32).
- **F** · [Links, causal arrows, networks](https://www.edwardtufte.com/notebook/links-causal-arrows-networks/), opening discussion of the evidential role of links (P33).
- **G** · [Maps moving in time](https://www.edwardtufte.com/notebook/maps-moving-in-time-a-standard-of-excellence-for-data-displays/), local numbers and contour labels (P34).

Compare the slopegraph with the plot-or-table criterion, arrows with the treatment of map labels, and density with the guidance on reproduction scale. An economical graphic can still need repeated numbers. The sampling trial tests that judgment.

## File fingerprints

SHA-256 of study files 01–15, in source order. The online supplement uses named passages. The first is plain TeX. The others are PDFs. For 15 the digest identifies the whole manual. A changed file calls for checking the edition and locators before carrying a conclusion forward.

~~~
01  747045b558d5da32f6ce59607cc823a27a0c4788ad2a606f2acd1e3c9e443d7e
02  f77d9967320ac330938277cc85bf2223ee088ee49bcbe99bd2f45aeadf8ac7a3
03  f38d9b36be1661518baaa1332282cf97cdf7685beffc610e3cdaf3a8f9b8bd47
04  0afcf0f0a63bb3133f40fac30e06ada4d65c14091cdb969bdddee217fa6270cf
05  1a96f52825951a3a4f19b9c5d8ea28db4e9f89c5c318a27518a1d2cfeea08229
06  6f3a2724b2c2a4b50c1d9c2b4f7bd95e15bc8a26ee90a4be87f51143d26a0322
07  4d99c6bac56a3c603ae09244d98f11dc49b80b587a76887b4ede3cd543c9d4a3
08  9bf404c2c75633a1f39aae97af0b2e9335ce6d83cf386c84906654589b4e82e6
09  b5635378df5d858f70a66cc847c3ddd19e8114eacf2eb92030a601e99e2d2571
10  216a54eb6a91b41c1e17a1b110f5cf74a5fa04110cf98029b9982f2fb07296c7
11  c0fceb68ecfb1117138c39a942d61e3f17fb2f0c825067e18c9c657c393049a1
12  db5f52595100f424fd115399c079954241ba2eadb26f3cd8812885354e85f6b9
13  e0fda2bf722207be040e256126c84f40381db4e62a99731407f23ba06e37a7ee
14  7052d0760750c97a9fa3ae6e00942768a809f84a05466d36dc9e38f906d98dfe
15  7b54dcd70bfae1469d6b395a36e7c4a95b80cf7eb5a77bf7ee4403d804bc3b73
~~~
