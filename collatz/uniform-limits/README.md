# Uniform exact-depth limits and sharp parity laws in pruned 3x+1 trees

**Boleslav Bobčík** · [Zenodo · all versions · 10.5281/zenodo.25619199](https://doi.org/10.5281/zenodo.25619199) · [v1.0.0](https://doi.org/10.5281/zenodo.25619200) · [Signed release v1.0.0](https://github.com/bbobcik/math/releases/tag/uniform-limits-v1.0.0) · [Related research](../RELATED.md)

At depth four the pruned tree at 1 has four leaves. Two of them
arrive at 1 for the first time. What happens to this fraction at
large depths? It tends to $7/16$ because the normalized level size
has a positive limit. An almost-everywhere theorem on 3-adic roots
could leave out 1, along with every other integer.

Use the shortcut map $T$, with one halving per tick. Let $N_k^*(x)$
count the integer starts prime to three that reach $x$ after exactly
$k$ ticks. Earlier visits are allowed. The paper proves three results
with constants independent of the integer root $x$ prime to three.

1. **Level size.** $(3/4)^k N_k^*(x)$ differs from a positive continuous
   profile $f(x)$ by $O(\exp(-c\log^2(2+k)))$. At a moving root the
   comparison value moves too. The normalized minimum and maximum
   have ordinary limits, giving the Applegate–Lagarias Extremal Limit
   Conjecture.
2. **Number of odd steps.** Choose a leaf uniformly. Its odd count has
   mean $k/4+h(x)$ up to a rapidly decreasing error. Its distance in
   total variation from $\mathrm{Bin}(k,1/4)$ is
   $|h(x)|/\sqrt{2\pi (3/16) k}+O(1/k)$. The sharp order $1/\sqrt{k}$
   occurs at a fixed member of each pair $x,2x$ with $x\equiv1\bmod3$.
   The shift takes both signs on integer roots. Its absolute value is
   at least $1/8$ on a set of Haar measure at least $1/2$.
3. **Running counts.** Read the path from the root. One can pair it
   with a word of independent Bernoulli$(1/4)$ trials so that the
   largest discrepancy between the two running counts has every
   fixed positive moment bounded independently of depth.

The paper also treats higher corrections, a specified near-central
odd count and an infinite path with profile-weighted transition
probabilities. The coupling gives a Brownian limit in both the finite
and infinite experiments and a law of the iterated logarithm for the
infinite path. The proof uses internal estimates from
[singletaps’ proof of Conjecture C′](https://github.com/singletaps/collatz-inverse-tree-growth/tree/abebb367e66a9bc160b644778bf053689e194212/cprime).
It gives no practical numerical threshold. Whether every positive
orbit reaches 1 remains open.

| Document | Source | Reading route |
|---|---|---|
| Uniform exact-depth limits and sharp parity laws in pruned 3x+1 trees | [Preprint](paper/uniform-limits.tex) | [Statements](paper/introduction.tex), [two comparisons](paper/comparisons.tex) and §§5–7 for the consequences. Return to §§3–4 and Appendix A for the proof of the comparisons. |
| Keeping count in a Collatz tree | [Illustrated synopsis](synopsis/synopsis.tex) | Follow the four leaves at 1, a two-bit cancellation and a repaired pair of paths. |
| The missing root | [Research story](origins/origins.tex) | Why the earlier growth result left a question at 1 and what changed during formalization. |

[Review guide and comparison with prior results](REVIEW.md) · [Lean proof map](../marked/) · [Verification guide](verification/)

## Build the documents

With Python 3 and Tectonic, run the following from this directory.

```sh
python3 -B paper/build.py all
```

Each PDF appears in the corresponding `build/` directory. Replace `all`
with `uniform-limits`, `synopsis` or `origins` to build one document.
All three use [the same version](paper/version.tex). To collect the
three PDFs and a checksum manifest in a separate unsigned directory,
run

```sh
python3 -B paper/build.py prepare
(cd paper/build/uniform-limits-v1.0.0 && sha256sum -c SHA256SUMS)
```

The build refuses to replace signed output. See the [signature verification instructions](../../README.md#verify-a-release) for the signed release.

## Verify the supplement

The proof imports the pinned C′ development in a separate Lean 4.36.0
package. The [formal correspondence](paper/verification.tex) links
the claims to declarations. For the exact forward counting conventions,
rates, marginals and quantifiers see the [consumer checks](verification/Check.lean).
From this directory on Linux run

```sh
verification/cache.sh
verification/verify.sh
python3 -B verification/kernels.py
```

The [verification guide](verification/) explains the proof checks,
finite enumerations and written deductions. This supplement does not
change the shared Lean library used by the earlier papers.

[CC BY 4.0 for the documents and illustrations, MIT for code and Lean](../../LICENSE.md)
