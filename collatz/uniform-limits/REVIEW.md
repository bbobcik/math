# Review guide for Uniform exact-depth limits and sharp parity laws

This is a review draft. Begin with [Theorems 1.1–1.3](paper/introduction.tex)
and the [two finite comparisons](paper/comparisons.tex). The main question
is whether they hold uniformly for the actual level at an individual root,
including 1. A fixed-precision average over roots can converge even when
the value at a single integer fails to converge.

Please report each substantive objection with a section, equation or
declaration, the first step that fails and its effect on the conclusions.
Separate a mathematical error from a missing explanation, a difference in
scope and a question of attribution. A shorter deduction from a prior
result would be particularly useful.

[Build the three reader copies](README.md#build-the-documents) · [Lean proof map](../marked/) · [Reproduce the checks](verification/)

## Claims and dependencies

The clock includes one halving at each odd tick. The tree keeps exactly
the starts prime to three, including those which arrived earlier and
returned. All legal words of a given length at a given root have the
same probability. In the running counts, position one is next to the root.

| Claim | Decisive step | Where to test the statement |
|---|---|---|
| Uniform positive leading term and both extremal limits | Apply Lemma 2.1 to a constant, sum in depth, use C′ for positivity, then compare the depth and precision limits. | [§5](paper/limits.tex), [Extremes](../marked/Profile/Extremes.lean), [Haar](../marked/Profile/Haar.lean) |
| Mean and first signed correction | Telescope against a smoothed test after removing its affine part. A forced doubling separates the shifts at each pair of roots by a quarter. | [§6](paper/correction.tex), [Law](../marked/Profile/Law.lean), [Sharp](../marked/Profile/Sharp.lean) |
| Signs and size of the correction | Integrate the centered mass over ternary classes, keeping the factor of one third on the odd branch. | [§6.6](paper/correction.tex), [first_equation](../marked/Profile/Mean.lean), [class_integrals](verification/deductions.py) |
| A single joint law controls all running counts | Lemma 2.2 bounds the cost of replacing a proposed word while matching its count history. | [§7](paper/tracking.tex), [Coupling](../marked/Profile/Coupling.lean), [Table](../marked/Profile/Table.lean) |
| Infinite path | Take finite horizons divisible by the block length. Pass to the limit first on cylinders, then over all late blocks. | [Corollary 7.1](paper/tracking.tex), [Infinite](../marked/Profile/Infinite.lean) |
| Path limits | Compare interpolated paths in the sup norm. Only the infinite coupling asserts an almost sure bound for all times. | [§7.5](paper/tracking.tex), [consumer](verification/Check.lean) for the couplings |
| All fixed orders and the central relative error | Higher differences give absolute errors. Separate control of small binomial probabilities gives relative errors. | [Appendix B](paper/orders.tex), [Higher](../marked/Profile/Higher.lean), [Relative](../marked/Profile/Relative.lean) |
| Coupling with a prescribed total | Bound every intermediate normalizing constant and match histories after drawing two nested completions. | [Appendix C](paper/conditioning.tex), [WeightedGrid](../marked/Profile/WeightedGrid.lean), [ConditionalTable](../marked/Profile/ConditionalTable.lean) |

## Where to challenge the argument

1. **The imported estimate.** Compare [Appendix A](paper/signed.tex)
   and [the adaptation](../marked/Marked/Estimates.lean) with
   [RawVisible](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawVisible.lean#L15)
   and [IntervalMain](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/IntervalMain.lean#L75).
   On the complement of the close event, insert the event indicator
   into the signed test before applying cancellation. On the event
   itself, verify the pointwise domination by the sum over witnesses.
   Check uniformity in the trit index including zero, the block index,
   the root, and the independently chosen sign on each history.
2. **Endpoint tests.** In [§3](paper/histories.tex) and [§4](paper/endpoints.tex)
   an integral odd inverse may land on a multiple of three. Check the
   factor $3/2$ for exactly one success before pruning. Explain why an all-ones block
   tests $3^b\mid y+1$, why the rotations are observable and why
   three suffice at each reduction of precision. The length $b=2^{60}$
   is even and $2^b-1$ is divisible by three exactly once. Try $b=6$
   to see why evenness alone is insufficient for the second test.
   Finally, move the short initial segment back into the argument,
   including prefixes ending at nonunits.
3. **Which limit?** Compare [Theorem 6.1, equation (26), p. 21 of the manuscript](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=21)
   with [class_limit](../marked/Profile/Cylinders.lean) and the literal
   expressions in [the consumer](verification/Check.lean). Check the
   factor $2/3$ between additive Haar density on the ternary integers
   and density for probability Haar measure on the units. The conjecture
   compares the extrema of two sequences. Taking an extremum inside
   an almost-everywhere statement would not suffice.
4. **Which signed law?** Test the right endpoint $k+1$ and the left
   endpoint zero. Check the factor of two between sum norm and total
   variation, including tied modes. Check that one cutoff works for every
   pair $x,2x$ with $x\equiv1\bmod3$. The choice of witness may depend
   on the pair and must stay fixed across depths. The argument leaves the
   sign of $h(1)$ open. As a cross-check, removing returns at 1 gives
   the depth $k-2$ law at 4 and subtracts $9/14$ from the limiting shift.
5. **How much is preserved?** In [the matching step](../marked/Profile/Matching.lean)
   the proposal is a pair. The successful label includes every old
   cut and the new cut. The entire tree word may change. Check
   the second marginal, the one-block allowance between cuts and the
   quantifier order in [running, fixed_total and streams](verification/Check.lean).
   The infinite tree law uses the profile at the endpoint of the prefix.
6. **Class averages.** Compare the integrals of $fh$ with those of $f$.
   At precision one the odd child ranges over all units. At higher
   precision the child may be a nonunit and the integral vanishes there.
   Check the strict inequality at class 25 modulo 27 by exact arithmetic.
   An average on a class does not determine the value at any named root.
7. **Small denominators.** In Appendix C the prefix is completed by
   provisional trials. Its distribution at an intermediate cut may
   differ from the actual prefix of a conditioned tree path. Check
   that the whole sequence of denominators is controlled, especially
   when a block crosses the cutoff of Appendix B. Check the common
   draw at the two feasible boundaries and the exceptional zero-mass
   prefixes. A separate coupling for each threshold would be insufficient.

## Closest comparisons checked through 25 December 2026

- [Applegate and Lagarias, §6, pp. 21–28 of the authors' manuscript](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=21).
  The precision is held fixed in the depth limit defining the class
  mean. The [Extremal Limit Conjecture](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=25)
  asks for agreement with the upper limit of the maxima and the lower
  limit of the minima. Theorem 1.1 gives ordinary limits on both sides.
  Equations (27), (34) and (38) already give the mean level size and
  the first two sets of class means. See [Corollary 6.1](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=24)
  for one direction of the extremal comparison, [Table 4](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=26)
  for rounded data and [p. 28](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=28)
  for the Limit Function Conjecture and (47)–(48). Their C♯ is C′ here.
  In the journal edition see [equation (6.1), p. 204](https://emis.de/ft/51981#page=12),
  [Extremal Limit Conjecture, p. 207](https://emis.de/ft/51981#page=15)
  and [Limit Function Conjecture, p. 208](https://emis.de/ft/51981#page=16).
- Garcia-Labiad, [Growth](https://doi.org/10.5281/zenodo.24295034),
  [v2, Theorems 1.3 and 7.2](https://doi.org/10.5281/zenodo.25461863),
  and [singletaps, v2.0.0](https://github.com/singletaps/collatz-inverse-tree-growth/tree/abebb367e66a9bc160b644778bf053689e194212/cprime).
  The former proves the exponential rate and the equivalence of C′
  to the Limit Function Conjecture. The latter proves C′. Their
  combination already gives uniform convergence of the class means.
  [Prior.lean](verification/Prior.lean) also recovers this convergence
  directly from the earlier Lean development. The main analytic input
  to the new estimate, including the cancellation inside a count class,
  is due to singletaps.

  There is also a direct deduction worth checking. At roots $x\equiv1\bmod 3$
  the earlier [StoppedSeries](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/BridgeCounts.lean#L19-L24)
  controls the sum over blocks and digits $j\ge1$ in the unmarked
  telescope of §3.3. The $j=0$ term in block $l$ costs at most
  $2q^{lb}$ since it requires an initial run of $lb$ zeros. Thus the
  normalized **unpruned** sizes already converge uniformly on this
  root class along block multiples. Forced doubling transfers the
  unpruned result to $2\bmod3$ at depths $lb-1$. Neither statement
  supplies the equicontinuity in §1.2. Can the earlier statements alone
  also give the pruned limit at every depth or its rate? The argument
  in §4 uses tests of the new count to recover the pruning condition.
- Leen, [Tilted 3-adic Syracuse laws](https://doi.org/10.5281/zenodo.23268831),
  [v1, Theorem A](https://doi.org/10.5281/zenodo.23268832), proves
  absolute continuity of the quarter law and estimates for its density.
  The random series in §5.2 has this law. The coefficient $3/2$ converts
  our density on the units to the additive Haar density on the units
  viewed as a subset of the ternary integers.
- Garcia-Labiad, [Quantitative limit laws](https://doi.org/10.5281/zenodo.25507977),
  [v1, Theorems 1.1–1.2](https://doi.org/10.5281/zenodo.25507978).
  This gives convergence through all depths almost everywhere, in
  shortcut and ordinary time, and terminal statistics on short windows.
  The live shortcut limit agrees with our normalization. Ordinary time
  charges a second tick at odd inputs. The first-visit ratio discussed
  there on page 3 for ordinary time remains a separate question.
- [u/cassian_mahler, Theorem 1](https://rstation.ai/problems/collatz/papers/422/v1)
  gives the almost-everywhere exponential and normalized Cesàro limits.
  It also gives period subtraction for unrestricted first hits.
  [u/lean_assurance_lab, §5, C1697](https://rstation.ai/problems/collatz/papers/437/v1)
  uses the same subtraction with reciprocal starting weights. Our
  fraction $7/16$ uses the positive individual-depth limit and equal
  weights on pruned leaves.
- Garcia-Labiad, [Exact totals](https://doi.org/10.5281/zenodo.25466521),
  [v1, Theorems 1.1 and 8.1 and §9](https://doi.org/10.5281/zenodo.25466522).
  Check the change of variables from a fixed number of gaps and their
  sum to ticks and odd inverses. The exponential size of an arithmetic
  fibre alone does not determine the relative error for its share of a
  uniform level.
- [Plasma AI, Theorem F](https://github.com/plasma-ai/collatz/blob/356812b5f350b4c518d42897b2b8d17495ff7754/paper/main.pdf).
  Part 1 treats $n$ odd inputs in $H=2n+O(\sqrt n)$ ticks at a fixed
  target. Part 2 supplies first visitors. Part 3 realizes prescribed
  profiles on selected families and allows exceptional times. Here
  the central total is near $H/4$ and the path law uses all legal words
  at that total. Theorem 1.3 concerns the full uniform level.
- [u/lyapunov_weaver, Theorem 1](https://rstation.ai/problems/collatz/papers/211/v1)
  counts starts in a dyadic interval whose odd and even counts stay
  close through the first visit to 1. Its matching lower estimate uses
  a joint mixing hypothesis. Leen, [Brownian structure](https://doi.org/10.5281/zenodo.23268764),
  [v2, Theorem A, part I](https://doi.org/10.5281/zenodo.23652463),
  surveys the forward path to its minimum for typical integer inputs.
  Our discrepancy compares two random running counts under a joint
  law, with the first marginal uniform at a given inverse depth.
- Ke, [collision bounds](https://doi.org/10.5281/zenodo.25604082),
  [v1.1.0](https://doi.org/10.5281/zenodo.25604083), works on quantitative
  estimates in the C′ proof. The constants in our asymptotics give no
  practical threshold.
- [Paper I](https://doi.org/10.5281/zenodo.25601108)
  [v1.1.1](https://doi.org/10.5281/zenodo.25610570) gives exponential
  growth. [Paper II](https://doi.org/10.5281/zenodo.25610712)
  [v1.1.0](https://doi.org/10.5281/zenodo.25613290) gives a binomial
  estimate at almost every unit root and a uniform result for empirical
  word frequencies. [Paper III](https://doi.org/10.5281/zenodo.25614404)
  [v1.0.0](https://doi.org/10.5281/zenodo.25614405) weights paths by
  $(3/2)^m$. Its critical distribution question uses a different law.

Further checks included [Kaya, §6.3](https://www.researchgate.net/doi/10.13140/RG.2.2.13052.37762)
on starting parity under a height ceiling,
[Mahler, Theorem 3](https://rstation.ai/problems/collatz/papers/435/v1)
on prime first meetings and
[Avitia, Theorems A–C](https://rstation.ai/problems/collatz/papers/436/v1)
on exceptional starts in an interval. Please flag any closer result,
including a consequence of a paper with different notation or a
revised proof repository. This is a selective comparison. It establishes
no claim of priority.
