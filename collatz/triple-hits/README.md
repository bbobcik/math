# An exact minimum for odd Collatz inputs containing `111` in their low bits

**Boleslav Bobčík** · <bolek@bobcik.com> · Paper VI · [Zenodo · all versions · 10.5281/zenodo.25700639](https://doi.org/10.5281/zenodo.25700639) · [v1.0.0](https://doi.org/10.5281/zenodo.25700640) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/triple-hits-v1.0.0)

| Document | PDF | TeX |
|---|---|---|
| An exact minimum for odd Collatz inputs containing `111` in their low bits | [Preprint · 20 pages](https://github.com/bbobcik/math/releases/download/triple-hits-v1.0.0/triple-hits-v1.0.0.pdf) | [Source](paper/triple-hits.tex) |
| One count per odd input | [Illustrated synopsis · 6 pages](https://github.com/bbobcik/math/releases/download/triple-hits-v1.0.0/triple-hits-synopsis-v1.0.0.pdf) | [Source](synopsis/synopsis.tex) |
| One bit short | [Research story · 3 pages](https://github.com/bbobcik/math/releases/download/triple-hits-v1.0.0/triple-hits-origins-v1.0.0.pdf) | [Source](origins/origins.tex) |

[Build the PDFs](#build-the-documents) · [Verification guide and smaller widths](verification/) · [Review guide](REVIEW.md)

## Two hits among three copies

Starting above one, take the odd part of $3x+1$ at each step and stop at
the first arrival at one. For example, $15\to23\to35\to53$ has three inputs.
Their low four bits are `1111`, `0111` and `0011`. [Paper V](../binary-triples/)
counted three overlapping copies. This paper counts the two inputs that contain
the word. The endpoint is excluded.

For a length $N$ and width $K$, let $F_K$ count the indices $0\le i<N$ where
the lowest $K$ bits of $x_i$ contain `111`. Pad short words on the left with
zeros. Keep paths with $x_N\ge x_0$. An intermediate dip or repeated value
is allowed. Write $d=\log_2 3$ and $\delta=2-d$.

* For **each** $N\ge19$ and **each finite** $K\ge49$ the minimum is
  $\lfloor\delta N\rfloor$. Both uniform cutoffs are sharp. Arbitrarily
  large starts congruent to 3 modulo 12 attain the minimum with distinct
  inputs and $x_i>x_0$ for every $1\le i\le N$. The start can depend on both
  parameters. A single start cannot attain the minimum at unbounded widths
  for a fixed $N\ge500$.
* For **each** such pair with $N\ge500$, equality forces exactly
  $\lfloor dN\rfloor$ halvings. The path exists at cut $N+D$ and is
  strictly below $x_0$ there. Some attaining start satisfies all the
  additional restrictions and stays strictly above $x_0$ at every
  earlier nonempty cut. The proof gives a sufficient onset of 500.
* At width 48, restricting to distinct inputs, the limiting minimum per
  input is $127\delta/128$. Earlier dips are still allowed. The
  [supplement](verification/#limiting-minima-at-the-smaller-widths) gives the
  corresponding limits at widths 1 through 47.

| Fractional part of $dN$ | Sharp deadline $D$ | Example length |
|---|---:|---:|
| $(0,\delta)$ | 1 | 501 |
| $(\delta,4\delta-1)$ | 4 | 500 |
| $(4\delta-1,7\delta-2)$ | 7 | 504 |
| $(7\delta-2,1)$ | 10 | 506 |

At length 506 and width 49, three examples with 210 hits and 801 halvings
first fall after 3, 5 and 10 further steps. The deadline bounds the latest
first fall after $N$. The conclusions do not decide the Collatz conjecture.

## Build the documents

With Python 3 and Tectonic, run the following from the repository root.
Tectonic may need to populate its package cache on the first run.

```sh
python3 collatz/triple-hits/paper/build.py all
```

The main paper is the default target. Other individual targets are
`synopsis` and `origins`. The source set here contains the diagrams and
shares [version.tex](paper/version.tex) and [bits.tex](paper/bits.tex)
across the three documents. The local outputs are

* `paper/build/triple-hits-v1.0.0.pdf`
* `synopsis/build/triple-hits-synopsis-v1.0.0.pdf`
* `origins/build/triple-hits-origins-v1.0.0.pdf`

The `prepare` target builds an unsigned set and a PDF checksum list in
`paper/build/triple-hits-v1.0.0/`. The build refuses signed or linked
outputs. Generated files are ignored.

## Verify the supplement

```sh
collatz/triple-hits/verification/verify.sh
```

The [Lean proof map](../hits/) links the minimum and descent theorems
to their proofs. The [verification guide](verification/) explains the
kernel checks and the separate Lean reproduction of the tables.
The [Lean proof of the sign comparison](../hits/#separation-of-powers)
uses Matveev’s theorem. The argument in §5 uses
[Ellison's Theorem 3](https://www.numdam.org/item/STNB_1970-1971____A10_0.pdf#page=6).

Under the author's direction OpenAI Codex developed most arguments and
computations, drafted the texts and reviewed the evidence. Claude (Opus) independently
reviewed the paper and reproduced the finite searches. See the author's
statement in [§8](paper/conclusion.tex).

[CC BY 4.0 for documents and illustrations, MIT for code](../../LICENSE.md).
