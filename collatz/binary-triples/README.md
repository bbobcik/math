# The threshold exponent for overlapping binary 111s on Collatz excursions

**Boleslav Bobčík** · Version 1.0.0 · Local review draft

The odd inputs 15, 23 and 35 have low four-bit words 1111, 0111
and 0011. They contribute two, one and zero copies of 111.
The next value, 53, is the endpoint. What is the smallest total
that can be achieved by choosing the starting integer?

Take $N$ distinct odd inputs above one, removing all factors of two
after each multiplication by three and addition of one. Require every
subsequent value through the endpoint to exceed the initial value.
Count overlapping copies within the lowest $K$ bits at each input.
Both $N$ and $K$ may influence the choice of start.

* As $K$ grows with $K=o(\sqrt N)$, the minimum per input tends
  to $25/3-12\log_2(3/2)$.
* For every fixed $\epsilon>0$, eventually throughout
  $K\ge N^{1/2+\epsilon}$ the minimum is $16\lfloor N/12\rfloor$
  plus the entry at $N\bmod 12$ of
  $(0,0,0,3,5,9,12,13,13,14,16,16)$. The limiting mean is $4/3$.
* For a target strictly between the means the first sufficient width
  is $N^{1/2+o(1)}$. The proof gives neither a limiting constant nor
  an effective onset. Requiring only an endpoint rise preserves the
  two limits but can lower the total by at least five.

The patterns describe finite words on positive paths. The result
does not decide the Collatz conjecture.

| Document | PDF after building | TeX |
|---|---|---|
| Research paper · 24 pages | [Paper](paper/build/binary-triples-v1.0.0.pdf) | [Source](paper/binary-triples.tex) |
| How few triples can you get? · 7 pages | [Illustrated synopsis](synopsis/build/binary-triples-synopsis-v1.0.0.pdf) | [Source](synopsis/synopsis.tex) |
| Four free rows · 4 pages | [Research story](origins/build/binary-triples-origins-v1.0.0.pdf) | [Source](origins/origins.tex) |

[Review guide](REVIEW.md) · [Lean proof map](../triples/) · [Verification guide](verification/)

## Build the documents

With Python 3 and Tectonic, run from this directory.

```sh
python3 -B paper/build.py all
```

Replace `all` with `binary-triples`, `synopsis` or `origins` for one
document. All three read [the same version](paper/version.tex).
The build protects signed output. To collect unsigned copies and check
their hashes locally, run

```sh
python3 -B paper/build.py prepare
(cd paper/build/binary-triples-v1.0.0 && sha256sum -c SHA256SUMS)
```

## Verify the supplement

On Linux with Elan, Python 3.10 or later and a C++17 compiler, run

```sh
verification/reproduce.sh
verification/cache.sh
LEAN_NUM_THREADS=4 verification/verify.sh
```

The cache step is optional. The [verification guide](verification/)
explains how to separate the checks. The Lean package uses the toolchain
of the imported arithmetic proof and leaves the earlier libraries unchanged.

[CC BY 4.0 for the documents and illustrations, MIT for original code and Lean](../../LICENSE.md)
