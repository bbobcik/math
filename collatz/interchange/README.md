# A single adjacent interchange decides first contact in Collatz paths

**Boleslav Bobčík** · <bolek@bobcik.com> · Paper VII · [Zenodo · all versions · 10.5281/zenodo.25702162](https://doi.org/10.5281/zenodo.25702162) · [v1.0.0](https://doi.org/10.5281/zenodo.25702163) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/interchange-v1.0.0)

| Document | PDF | TeX |
|---|---|---|
| A single adjacent interchange decides first contact in Collatz paths | [Preprint · 27 pages](https://github.com/bbobcik/math/releases/download/interchange-v1.0.0/interchange-v1.0.0.pdf) | [Source](paper/interchange.tex) |
| Two neighboring bits | [Illustrated synopsis · 6 pages](https://github.com/bbobcik/math/releases/download/interchange-v1.0.0/interchange-synopsis-v1.0.0.pdf) | [Source](synopsis/synopsis.tex) |
| The last time below | [Research story · 3 pages](https://github.com/bbobcik/math/releases/download/interchange-v1.0.0/interchange-origins-v1.0.0.pdf) | [Source](origins/origins.tex) |

[Build the documents](#build-the-documents) · [Lean proofs and reproduction](verification/) · [Review guide](REVIEW.md)

## Two paths to 20

One tick halves an even integer and sends an odd integer $x$ to
$(3x+1)/2$. In [Said Duran's example](https://doi.org/10.5281/zenodo.25501036)
we reach 20 from 15 in six ticks, four of them odd.
From 13 we reach 20 in a single odd tick. The original path from 15
first falls below its start one tick after the meeting.

Observe a path from $n>1$ through its first strict descent below $n$,
including that cut. If it never descends, all cuts are observed. A visitor
starts at a positive integer less than $n$. It may take any number of ticks,
including zero, to reach the observed value. It qualifies if it has used
at most as many odd inputs as the original path has used so far.

## Two decisions after the same history

Write the input parities in time order, with `0` for even and `1` for odd.
Every positive start realizing a given record is called a lift.
A group is a maximal string of consecutive copies of `011`. A complete
return goes from the start of one group to the start of the next.
Three extra bits `011` identify the last boundary without advancing the
tested clock.

* **Theorem 1.1.** Fix any lower height factor $H>1$ and any finite list
  of complete returns, possibly empty. For every sufficiently long opening
  of ones, two records can agree for arbitrarily many further ticks and
  differ only by `001` versus `010` in the final return. The pair of
  endings is fixed. Every lift on the first side has first eligible
  contact at the tested endpoint. Every lift on the second side has
  none through that endpoint.
* Both paths stay strictly above their starts after time zero through
  the endpoint. From the end of the opening, each height divided by its
  own start stays between $H$ and a fixed upper bound. Runs and returns
  have bounded lengths. Corresponding returns agree in counts and
  directions, and the normalized heights at corresponding entrances
  approach one another uniformly over all lifts. Each qualifying visitor
  misses the opening and matches after the later run of ones with a
  positive excess of remaining odd inputs. Its last value below $n$ is
  within a bounded number of ticks of contact.
* **Proposition 5.1.** In a separate explicit pair the first 2,014
  input parities agree. The last two tested bits occur in opposite
  orders. At tick 2,016 each record has used 1,589 odd and 427 even
  ticks. Two visitors on the successful side take 1,010 and 1,009 ticks,
  using 955 and 954 odd inputs respectively.

The two records require different starts. Each has arbitrarily large
positive lifts. The starts may change as the common history grows.
The construction gives no single positive orbit known to avoid descent
forever.

## Build the documents

Run the series document builder from the repository root with Python 3
and Tectonic. An initial build may require access to the TeX package cache.

```sh
python3 collatz/interchange/paper/build.py all
```

Individual targets are `interchange` (the default), `synopsis` and
`origins`. All three use [version.tex](paper/version.tex) and
[bits.tex](paper/bits.tex). The illustrations are in the TeX sources.
The generated PDFs are ignored.

* `paper/build/interchange-v1.0.0.pdf`
* `synopsis/build/interchange-synopsis-v1.0.0.pdf`
* `origins/build/interchange-origins-v1.0.0.pdf`

The `prepare` target creates an unsigned set and checksums for the PDFs in
`paper/build/interchange-v1.0.0/`. The builder refuses signed or linked
outputs. The [release manifest](https://github.com/bbobcik/math/releases/download/interchange-v1.0.0/SHA256SUMS)
also covers the sources in the tagged revision. See
[Verify a release](../../README.md#verify-a-release).

## Verify the proofs

Both statements are [defined together](verification/Interchange/Statements.lean).
The proofs of [Theorem 1.1](verification/Interchange/Family.lean) and
[Proposition 5.1](verification/Interchange/Finite.lean) use Lean 4.37.1.
The [verification guide](verification/) maps the arguments and calculations
to declarations and gives the clean build, statement checks and kernel replay.
Keep the [shared Collatz sources](../formal/Collatz/) at their relative
location when reproducing the proofs.

Under the author's direction OpenAI Codex developed most arguments and
calculations, wrote the Lean proofs, drafted the texts and reviewed the
evidence. Claude (Opus) independently reviewed the arguments and
reproduced the finite calculations from the text.
See the [author's statement in §11](paper/status.tex).

[CC BY 4.0 for documents and illustrations, MIT for code](../../LICENSE.md).
