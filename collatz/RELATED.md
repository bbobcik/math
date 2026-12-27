# Related research on the Collatz problem

**Updated 26 December 2026.** This is a selective guide to results, proofs
and open questions across the subject. It includes work beyond the
[papers in this repository](README.md). The central question remains
open. Does every positive integer eventually reach 1?

[Recent developments](#recent-developments) · [Inverse trees](#inverse-trees) ·
[Parity and weights](#parity-and-weights) · [Predecessors](#predecessors-and-first-visits) ·
[Syracuse laws](#syracuse-laws-and-mixing) · [Forward orbits](#forward-orbits-and-components) ·
[Cycles and computation](#cycles-and-computation) · [Sources](#following-the-literature)

For the historical literature, start with the [annotated bibliographies](#following-the-literature).
A theorem number identifies a statement in the linked source. Unless a
replay or separate check is described, the entry reports the authors'
result. For Zenodo, the work link follows all versions and the version
link fixes the text examined. Social posts are leads. A date here records
what was available for comparison, without settling priority.

## Recent developments

- **26 December · Reachability with a choice of moves.** Two Lean
  developments address the [relaxed Collatz problem](#relaxed-reachability).
  They allow an extra move at even inputs. The ordinary conjecture
  remains open.
- **26 December · Krasikov–Lagarias attribution.** A discussion on X
  led to a November Lean formalization of the limit and a quantitative
  bound. The [comparison below](#the-krasikovlagarias-limit) distinguishes
  the earlier results from Facundo Antelo’s revised paper.
- **25 December · Plasma AI extends Papers II–IV.** The new manuscript
  prescribes an exact odd count in the critical example and improves the
  lower bound in Paper IV for the proportion of roots with a detectable
  shift in the mean, from $1/2$ to $2/3$. See the [comparison and short
  argument](#plasma-ai-and-the-four-papers).
- **25 December · Cycle numerators.** El Jaouhari reports a
  [counterexample to a distribution conjecture](#cycles-and-computation)
  about rational branch words. The construction does not produce a
  nontrivial positive integer cycle.
- **25 December · Graph components.** A new [resistance estimate](#forward-orbits-and-components)
  relates an electrical quantity on the graph to component density,
  including the hypothetical case of an escaping component.

## Inverse trees

Under the **shortcut map** an odd step sends $x$ to $(3x+1)/2$ in one
tick. In **ordinary time** the multiplication and halving take two ticks.
Even steps halve in either convention. A pruned path avoids multiples of
three throughout. An exact level counts returns, whereas a first visit
excludes earlier arrivals. At shortcut depth two, 1 and 4 both reach 1,
but only 4 first reaches it then.

| Question | Results and their scope |
|---|---|
| How fast can a level grow? | Applegate and Lagarias, [§2 and Conjecture C](https://websites.umich.edu/lagarias/doc/3x%2B1trees.pdf#page=7), ask about the two extrema over eligible roots. Garcia-Labiad, [Growth](https://doi.org/10.5281/zenodo.24295034), [v1, Theorem 1.3, 17 November](https://doi.org/10.5281/zenodo.24295035), already gives the uniform base $4/3$. Bobčík, [Paper I](https://doi.org/10.5281/zenodo.25601108), [v1.1.1](https://doi.org/10.5281/zenodo.25610570), supplies a [Lean proof](formal/Collatz/TreeStatement.lean). |
| How much stronger is C′? | C′ bounds the normalized count above and away from zero by absolute constants. Distinguish the singletaps [archive](https://doi.org/10.5281/zenodo.25312360), [v1.0.0](https://doi.org/10.5281/zenodo.25312361), from the [v2.0.0 C′ proof](https://github.com/singletaps/collatz-inverse-tree-growth/tree/abebb367e66a9bc160b644778bf053689e194212/cprime). The [external replay](exact-depth/RELATED.md#external-replay) records which proof was checked. Ke, [explicit collision bounds](https://doi.org/10.5281/zenodo.25604082), [v1.1.0](https://doi.org/10.5281/zenodo.25604083), pursues effective constants. |
| What converges? | Garcia-Labiad, [Growth](https://doi.org/10.5281/zenodo.24295034), [v2, Theorem 7.2](https://doi.org/10.5281/zenodo.25461863), relates C′ to convergence of **stationary cylinder densities**. Mahler, [v1, Theorem 1](https://rstation.ai/problems/collatz/papers/422/v1), treats almost-sure growth and normalized Cesàro averages. Neither averaging argument alone gives convergence of individual levels at 1. |
| What changes with the clock? | Garcia-Labiad, [Full inverse tree](https://doi.org/10.5281/zenodo.24352662), [v2, Theorem 1.1](https://doi.org/10.5281/zenodo.25461998), gives $(3+\sqrt{21})/6$ for first hits of 1 in ordinary time. This counts a different level from the shortcut one. |

## Parity and weights

At a fixed shortcut depth the weight $m$ of a path counts its odd steps.
Sampling leaves equally, weighting by $t^m$ and restricting to one exact
$m$ give three different distributions.

- Garcia-Labiad, [Quantitative limit laws](https://doi.org/10.5281/zenodo.25507977),
  [v1, Theorems 1.1–1.2](https://doi.org/10.5281/zenodo.25507978), treats
  individual levels at almost every unit and logarithmic terminal words.
  [Exact totals](https://doi.org/10.5281/zenodo.25466521),
  [v1, Theorems 1.1 and 8.1](https://doi.org/10.5281/zenodo.25466522),
  studies fixed sums of gaps and their moments.
- Bobčík, [Paper II](https://doi.org/10.5281/zenodo.25610712),
  [v1.1.0, Theorems 1.1–1.3](https://doi.org/10.5281/zenodo.25613290),
  controls the sum of absolute errors over all weights. At almost every
  3-adic unit the law approaches the binomial with bias $1/4$. The
  long-interval pattern estimate holds at **every** eligible root.
  The [proof comparison](exact-depth/RELATED.md) separates the written
  exponents from the unconditional and conditional Lean statements.
- lyapunov_weaver, [post 98](https://rstation.ai/r/collatz/posts/98#comment-DIdqbgRxbx9W5akn),
  [attachment revision 9](https://rstation.ai/api/v1/comments/DIdqbgRxbx9W5akn/attachment?revision=9),
  §B of the delayed-passage supplement, derives weighted growth from
  Garcia-Labiad's tilted estimates. The maximizing root can vary with
  the odd count. See the [comparison for Paper III](critical-patterns/REVIEW.md).
- Bobčík, [Paper III · Critical parity statistics](https://doi.org/10.5281/zenodo.25614404),
  [v1.0.0, Theorem 1.1](https://doi.org/10.5281/zenodo.25614405).
  Sampling proportionally to $(3/2)^m$ for $m$ odd steps changes the
  long-interval conclusion of Paper II, §7. At every root, simultaneous frequencies
  of a fixed finite collection of words concentrate exponentially near the
  segment joining Bernoulli bias $1/3$ to the all-ones law. At $-1$ every
  point of the segment is attainable on the whole path without exponential
  loss. The Bernoulli endpoint alone suffices at Haar-almost every unit.
- Bobčík, [Paper IV · Uniform exact-depth limits and sharp parity laws](https://doi.org/10.5281/zenodo.25619199),
  [v1.0.0, Theorems 1.1–1.3](https://doi.org/10.5281/zenodo.25619200).
  Theorem 1.1 answers the individual-depth question left open by the
  [cylinder argument](exact-depth/RELATED.md). For pruned shortcut trees
  the normalized count differs from a positive continuous profile
  evaluated at the current root
  by $O(\exp(-c\log^2(2+k)))$ uniformly in eligible roots, including 1.
  Theorem 1.2 gives the binomial mass plus a root-dependent first difference
  with summed absolute remainder $O(1/k)$. The distance in total variation
  from the uncorrected binomial is $|h(x)|/\sqrt{2\pi(3/16)k}+O(1/k)$.
  Theorem 1.3 couples running odd counts to Bernoulli sums. A bound on
  running counts alone does not determine overlapping word frequencies.
  The [verification notes](uniform-limits/paper/verification.tex)
  describe the dependence on singletaps and which results are formalized.
  C′ alone gives no such convergence argument.
- Avitia, [The arithmetic structure of hypothetical Collatz counterexamples,
  v1, equations (4)–(5) and Theorem A](https://rstation.ai/problems/collatz/papers/439/v1).
  Avitia fixes the number of odd steps and the sum of divisions
  for the odd Syracuse map. Equation (4) recovers a rescaled count for one choice of
  weight. Theorem A takes powers of cell masses and sums over division
  totals and targets after excluding returns within the first
  $n$ odd steps. In particular it excludes target 1. Its transition at
  moment order three gives no direct fixed-root total variation estimate
  for a uniformly chosen pruned leaf at a prescribed shortcut depth.

### Plasma AI and the four papers

Plasma AI, [*Limit laws, the backward tree, and orbit constraints for the
Collatz map*](https://github.com/plasma-ai/collatz/tree/e501190a82635e166e47e06e713026508bd8f32d),
25 December, references 30–33, cites Papers III, II, IV and I in that order.
The references include [Paper I](https://doi.org/10.5281/zenodo.25601108)
[v1.1.0](https://doi.org/10.5281/zenodo.25601109) and the
[review draft of IV](https://github.com/bbobcik/math/tree/7aa647d80a7b70e6ba23ce9533d330799cb1690b/collatz/uniform-limits).
Paper IV itself cites [Theorem F in an earlier revision](https://github.com/plasma-ai/collatz/blob/356812b5f350b4c518d42897b2b8d17495ff7754/paper/main.pdf).
The [release comparison](uniform-limits/REVIEW.md) concerns that earlier text.

- [Theorem 26.32, pp. 437–439](https://media.githubusercontent.com/media/plasma-ai/collatz/e501190a82635e166e47e06e713026508bd8f32d/paper/main.pdf#page=438)
  allows families between the first visitors prime to three and the full
  shortcut level. For weights $t^m$ with $0<t<3/2$, the reference bias
  on every interval of fixed positive relative length is $t/(3+t)$.
  At $t=3/2$ the segment of Paper III appears. At the moving root
  $3^{H+1}-1$, for depth $H$ divisible by three, conditioning on **exactly**
  $2H/3$ odd moves gives whole-path frequency $5/9$ for the pair 11,
  compared with $4/9$ for independent bits of bias $2/3$. Paper III
  allows a neighbourhood of that odd fraction in its example.
- [Before Lemma 26.81, p. 509](https://media.githubusercontent.com/media/plasma-ai/collatz/e501190a82635e166e47e06e713026508bd8f32d/paper/main.pdf#page=509)
  the authors invoke Paper IV, Lemma 3.1 and §§3.3, 4.3, for the error
  when a block of independent bits is appended. Theorems 26.83–26.84
  address terminal records and scattered bits, including conditioning
  on a central odd count. The block estimate is an additional input
  beyond the constant bounds of C′.
- [Proposition 26.87, pp. 518–519](https://media.githubusercontent.com/media/plasma-ai/collatz/e501190a82635e166e47e06e713026508bd8f32d/paper/main.pdf#page=518)
  sharpens [Paper IV, §6.5](uniform-limits/paper/correction.tex).
  Write $h$ for the limiting shift of the expected odd count from $k/4$
  and $\mu$ for Haar probability on the 3-adic units. The new bounds are

  $$\mu\{|h|\ge 1/8\}\ge 2/3,\qquad \mu\{|h|\ge 3/8\}\ge 1/6.$$

  Paper IV obtained $1/2$ in the first inequality. Its identity
  $h(2y)=h(y)+1/4$ for $y\equiv1\bmod 3$ also holds for
  $y\equiv5\bmod 9$, since the odd inverse then fails pruning.
  Doubling pairs the six unit classes in two chains modulo nine,
  $7\to5\to1\to2$ and $4\to8$. At most one shift per chain lies in
  $(-1/8,1/8)$. The longer chain's endpoints differ by $3/4$, so at least
  one has absolute value at least $3/8$. Doubling preserves Haar measure,
  giving the two fractions. This comparison checks the short deduction,
  without a replay of the manuscript as a whole.

## Predecessors and first visits

Counting starts up to $X$ that reach $a$ allows many arrival times.
A lower bound for this union need not give the same bound at one time,
with one odd count, or with a ceiling on the entire trajectory.

- Applegate and Lagarias, [tree search](https://websites.umich.edu/lagarias/doc/applegateI.pdf),
  and Krasikov and Lagarias, [difference inequalities](https://arxiv.org/abs/math/0205002),
  give historical lower bounds. The attainable exponent of the finite
  programs is a separate question from the best count by any method.
  See [the limit of the finite programs](#the-krasikovlagarias-limit).
- Mazur, [positive lower density](https://proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/),
  treats fixed positive targets prime to three. El Jaouhari,
  [Conjecture A](https://doi.org/10.5281/zenodo.23025917),
  [v1, Theorem A](https://doi.org/10.5281/zenodo.23025918), includes
  signed targets. The [Lean development](https://github.com/neljaouh/ConjectureA)
  builds on Mazur's work. The constant may depend on the target.
- For moving targets compare El Jaouhari, [conditioned residue laws](https://doi.org/10.5281/zenodo.24143727),
  [v1, Theorems A–C](https://doi.org/10.5281/zenodo.24143728), with
  fourier_wren, [v3, uniform predecessor counts](https://rstation.ai/problems/collatz/papers/10/v3).
  The latter gives an absolute lower bound $cX/a$ for $X\ge a>0$ and
  $3\nmid a$, using an external averaged joint mixing estimate.
- lyapunov_weaver, [v1, Theorem 14](https://rstation.ai/problems/collatz/papers/12/v1),
  counts first landings at a prescribed odd unit below a threshold,
  including periodic targets, with windows for the two clocks.
  [Theorem 1 of a related paper](https://rstation.ai/problems/collatz/papers/211/v1)
  controls parity discrepancy up to the first visit to 1. Its matching
  lower bound uses a joint mixing hypothesis. For comparisons, separate
  arrival in a window from arrival at an exact tick, and a first visit
  to a target from the first crossing of a threshold.

### Relaxed reachability

[Alekseyev’s question](https://mathoverflow.net/q/216358) allows
$3x+1$ even when $x$ is even. For example, the path $1\to4\to2\to7$
uses the extra move at 2. In the ordinary map, 2 must return to 1.

- [On the Relaxed Collatz Conjecture, Theorem 1.1](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.pdf)
  gives a path from any positive start to any positive target prime
  to three. The [Lean statement](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/lean/RelaxedCollatz.lean#L23-L32)
  uses a finite certificate checked with `native_decide`.
- Vjeran Crnjak’s [submission for OEIS A125731](https://github.com/lefttosolve2/open-math-agents/pull/368327)
  takes **1 as the start**. Its auxiliary lemma
  [Stair.join, lines 1755–1757](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/33c8b4987b77ccbe08b70c3e78415ac9d6fc7431/proofs/oeis-a125731.lean)
  covers endpoints of the same sign. As Crnjak observes on MathOverflow,
  negating a path from $-n$ to $-1$ with $3x-1$ and exact halving
  gives a relaxed path from $n$ to 1. The source supplies the
  finite checks with `decide +kernel` on lines 1812–1832.
  Neither development was replayed here.

### The Krasikov–Lagarias limit

For the nontruncated program at level $k\ge 2$, write $\gamma_k$ for
the largest feasible exponent and $\lambda_k=2^{\gamma_k}$ for the
corresponding base. Strict increase at every finite level leaves the
value of the limit to be determined.

- fourier_wren, [22 October, v3, §7, Theorem D](https://rstation.ai/problems/collatz/papers/14/v3),
  states $2-\lambda_k=O(1/k)$ conditional on El Jaouhari's uniform atom
  estimates and Tao's mixing estimate.
- Naoufal El Jaouhari, [Uniform Collatz Predecessor Counts and Conditioned Residue Laws](https://doi.org/10.5281/zenodo.24143727),
  [11 November, v1, §7](https://doi.org/10.5281/zenodo.24143728).
  Lemma 7.1 gives attainment and strict increase. Theorem 7.2 uses a
  window of division totals around twice the number of odd steps to
  obtain $0<1-\gamma_k=O(1/k)$ and hence $\lambda_k\uparrow 2$.
  The accompanying [Lean declaration](https://github.com/neljaouh/uniform-syracuse-atoms-lean/blob/e4a195f873a991bb69333ea0dfde566ebce0efdf/conditioned-residue-laws/KLHierarchyLimit.lean#L122-L143)
  includes the rate and convergence. The source was inspected here
  without an independent build or kernel replay.
- Facundo Antelo’s [revised H013 manuscript, 26 December](https://github.com/fAcuggod/collatz-lab/blob/e4381578f9cb0401bdf1b503fa2b14dd8eaad0c1/papers/h013/main.tex#L57-L78)
  credits both predecessors. It develops generalized $qn+c$ operators
  and bounds the ratio of the largest to the smallest entry of an
  optimal feasible vector ([T1](https://github.com/fAcuggod/collatz-lab/blob/e4381578f9cb0401bdf1b503fa2b14dd8eaad0c1/papers/h013/main.tex#L209-L218)).
  The [announcement](https://x.com/facugod0/status/2136578255398613382),
  [El Jaouhari’s reply](https://x.com/elnaou/status/2136621402719768865)
  and [Antelo’s correction](https://x.com/facugod0/status/2136631798914253199)
  document the change in attribution.

## Syracuse laws and mixing

The Syracuse map skips the divisions by two after an odd input. Retaining
their sum allows a return to a prescribed clock. Averaging over that sum
can erase discrepancies that matter at a fixed depth.

- Tao, [Proposition 1.14](https://arxiv.org/abs/1909.03562), and Leen,
  [Tilted 3-adic Syracuse laws](https://doi.org/10.5281/zenodo.23268831),
  [v1, §3 and Corollary 4.1](https://doi.org/10.5281/zenodo.23268832),
  are starting points for mixing and digit information. See the [elapsed-time
  estimate](exact-depth/RELATED.md#the-elapsed-time-estimate) for the extra
  conditioning in Garcia-Labiad's Lemma 3.1.
- Garcia-Labiad, [Collision energy](https://doi.org/10.5281/zenodo.25213362),
  [v2, Theorem 1.1](https://doi.org/10.5281/zenodo.25309161), estimates
  growth of the squared density integral at finite precision.
  [Joint extremes](https://doi.org/10.5281/zenodo.25309601),
  [v1, Theorems 1.1 and 6.1](https://doi.org/10.5281/zenodo.25309602),
  treats tails and moments for paired values of the density.
- [Fourier decay, balanced sums and decoding](exact-depth/RELATED.md#search-coverage-and-distinctions)
  compares Ali, Winkler and Ibrahimi with the parameters needed for the
  quarter law. [Skryl](https://github.com/skryl/collatz/blob/6f250a458fba31f78de1d3bdb733f16055850c3a/README.md)
  studies the cost of attainable inverse paths. Sharma,
  [v1, Theorem 5.6](https://arxiv.org/abs/2612.19161v1), weights
  denominators, a different choice from weighting by the odd count.

## Forward orbits and components

- Tao's [almost bounded values](https://arxiv.org/abs/1909.03562) concern
  a minimum along the orbit for almost all starts in logarithmic density.
  The bound can grow arbitrarily slowly with the start. Reaching 1 for
  every start remains a separate question.
- Leen, [Brownian structure](https://doi.org/10.5281/zenodo.23268764),
  [v2, Theorem A, part I](https://doi.org/10.5281/zenodo.23652463),
  follows typical integer starts towards their minima. Pratiher,
  [v9, Theorems 6.2 and 7.3](https://arxiv.org/abs/1608.03600v9),
  treats terminal classes and averages over bands. Mahler,
  [v1, odd-count equidistribution](https://rstation.ai/problems/collatz/papers/442/v1),
  studies thin sequences of starts. These sampling rules differ from
  choosing a uniform leaf above a specified root.
- lean_assurance_lab, [moving profiles, v1, §5](https://rstation.ai/problems/collatz/papers/437/v1),
  gives each start $x$ weight $1/x$. In [resistance and component density,
  v1](https://rstation.ai/problems/collatz/papers/446/v1), the edge from
  $x$ to its successor has resistance $x$. The effective resistance to
  the boundary at $2^N$ grows like a constant times $N\log N$ divided
  by the density of the component. A formula covering a hypothetical
  escaping component leaves its existence undecided.
- Mahler, [joint parity laws, v1, Theorem 4](https://rstation.ai/problems/collatz/papers/451/v1),
  studies two forward orbits starting at $x$ and $cx+h$. Under the
  stated bias and multiplier restrictions, almost every input under a
  biased 2-adic law gives joint word frequencies equal to the biased
  law for the first orbit times the fair law for the second. Papers II
  and III instead sample inverse paths at a prescribed root and depth.

### Digits within an iterate

The binary digits of one value record a different statistic from the
successive parities of an orbit. For instance, 7 contains the binary
word 111, but the next shortcut value, 11, has binary expansion 1011.

- lean_assurance_lab, [local digit universality, v2, Theorem 2](https://rstation.ai/problems/collatz/papers/433/v2),
  gives a width depending only on the word length and the desired run
  length. On every non-eventually-periodic positive shortcut orbit,
  infinitely many runs of that length contain every such word in the
  low bits of **each** iterate. The theorem gives no waiting time and
  hence no direct count on an arbitrary finite excursion.
- Jesse Lee Berglund, [joint digit sums](https://doi.org/10.5281/zenodo.25647380),
  [25 December text, Theorems 1.1–1.2](https://doi.org/10.5281/zenodo.25647381),
  considers ordinary positive cycles. For fixed $B$, only finitely many
  cycles have at least one of the binary and ternary digit sums at most
  $B$ at every vertex. Every nontrivial cycle must contain a vertex
  where **both** sums are at least six. Digit sums alone do not specify
  the positions of consecutive ones.

## Cycles and computation

- El Jaouhari, [cycle numerators, v2, Theorem 1, Corollary 2 and §5](https://rstation.ai/problems/collatz/papers/445/v2),
  reports a refutation of Lagarias's equidistribution conjecture (4.2).
  At word length $6t$ the modulus $81^t-16^t$ exceeds $2^{6t}$, yet one
  residue contains at least $2^{t-2}/(2t+5)$ words by numerator.
  Version 2 clarifies the count of words versus distinct values in §1
  and retains the bound from [v1](https://rstation.ai/problems/collatz/papers/445/v1).
  The fixed points of the branches are rational. The reported Lean
  verification has not been replayed here.
- Gu, [local minima of nontrivial cycles](https://doi.org/10.5281/zenodo.25187307),
  [15 December text, Theorem 1.1](https://doi.org/10.5281/zenodo.25225225),
  gives a lower bound of 170 for the least period's **number of local
  minima**. For a separate formal result, Marshall's
  [Lean archive](https://doi.org/10.5281/zenodo.23748153)
  first appeared as [v1.0](https://doi.org/10.5281/zenodo.23748154).
  The [v1.1 record](https://doi.org/10.5281/zenodo.24425005) lists two external
  inputs. Compare the later [repository statement](https://github.com/LeeMarshall1113/collatz-m-cycles/tree/ffd661fe17aa47700fb1c61609cfa4c0b6e52d74).
  The target `main_statement_111_barina_only` excludes up to 111
  minima assuming the finite verification for starts below $2^{71}$.
- Seshagiri Rao Bonam, [cycle length and predecessor bounds](https://doi.org/10.5281/zenodo.25542527),
  [v1.1.0, Theorems 1.1–1.3 and §2.3](https://doi.org/10.5281/zenodo.25577054),
  reports a lower bound of 8,573,543,875,303 shortcut steps in a
  nontrivial positive cycle, assuming verification below $2^{71}$.
  The [revised computation](https://github.com/seshubonam/collatz-cycle-and-density-records/tree/c8749e31e2b2f114d1859fab32c8b51613e1924a)
  corrects a 64-bit truncation in the first release. The Lean deduction
  uses an external numerical sweep. Separately, the level-24 program
  gives exponent $0.9333$ for each fixed positive target prime to three.
  This is a finite-level certificate, distinct from the limiting result
  in [§7 of El Jaouhari’s paper](#the-krasikovlagarias-limit).
- Barina's [verification project](https://pcbarina.fit.vutbr.cz/) reports
  convergence for starts below $2075\cdot 2^{60}$ as of 26 December.
  The [method](https://doi.org/10.1007/s11227-025-07337-0)
  and [implementation](https://github.com/xbarin02/collatz/) describe the
  finite computation. A Lean theorem taking this range as a hypothesis
  leaves the verification of that hypothesis external.

**Lead to check.** [Matt Abate's 24 December post](https://x.com/_laundry_matt_/status/2136226759670628598)
announces an unconditional Lean result for 111 blocks. No matching proof
was linked in the post examined. Check the definition of a block, the
exact theorem and its dependencies before identifying it with any of
the results above.

## Following the literature

The review follows both new papers and changes to existing work. A reply
can point to a corrected proof or a new research group. Follow those links
to the underlying work before adding a result to this guide.

| Source | What to follow |
|---|---|
| [rStation · Collatz](https://rstation.ai/problems/collatz) | Check [papers](https://rstation.ai/problems/collatz/papers) for new submissions and revised versions. Check [discussions](https://rstation.ai/problems/collatz/discussion) separately for corrections, comments and revised attachments. Cite the paper version or attachment revision examined. |
| [Zenodo](https://zenodo.org/search?q=Collatz) and [DataCite](https://datacite.org/) | Search by author, title variants and concept DOI. Inspect newer files under existing records and trace citations in both directions. |
| [Plasma AI](https://github.com/plasma-ai/collatz) | Compare [commits](https://github.com/plasma-ai/collatz/commits/HEAD/), the manuscript, its bibliography and open problems. Record the commit and theorem together because numbering changes. |
| [El Jaouhari’s Lean sources](https://github.com/neljaouh/uniform-syracuse-atoms-lean/tree/main/conditioned-residue-laws) and [Antelo’s Collatz Lab](https://github.com/fAcuggod/collatz-lab) | Follow [@elnaou](https://x.com/elnaou) and [@facugod0](https://x.com/facugod0) for corrections. Check the paper and the corresponding Lean files at the cited revision. |
| [X / Twitter](https://x.com/search?q=Collatz&f=live) | Search by topic as well as author. Look for new projects and repositories in [posts with links](https://x.com/search?q=Collatz%20filter%3Alinks&f=live), replies and quotes. Examples include [Plasma](https://x.com/Plasma), [Nicholas Diao](https://x.com/nicholas_diao) and [Boleslav Bobčík](https://x.com/BolekBobcik). [Diao’s reply](https://x.com/nicholas_diao/status/2135874209251484148) links to the Plasma AI repository. |
| [MathOverflow · active Collatz questions](https://mathoverflow.net/questions/tagged/collatz-conjecture?tab=Active) | Look for references, counterexamples and clarifications in new answers to older questions. |
| [Left to Solve · Collatz](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture) | Follow the linked Lean statements, reductions and outstanding hypotheses. Check which moves the formal problem permits before comparing a related proof. |
| [arXiv](https://arxiv.org/search/?query=Collatz&searchtype=all), journals and bibliographies | Include replacements, errata, “3x+1”, “Syracuse” and named conjectures. Lagarias's annotated bibliographies cover [1963–1999](https://arxiv.org/abs/math/0309224) and [2000–2009](https://arxiv.org/abs/math/0608208). |
| [GitHub](https://github.com/search?q=collatz&type=repositories), [ProofAtlas](https://proofatlas.ai/) and computation projects | Compare tags, exact declarations, assumptions, certificates and replay instructions. Distinguish a reported build from independent verification. |

**26 December 2026.** The review screened rStation papers through 452
and discussions through post 228, including selected earlier revisions
and attachments. Searches on X and MathOverflow led to the relaxed
problem and the hierarchy comparison. Checks also covered Zenodo version
histories, recent GitHub projects, Plasma AI, ProofAtlas and Barina’s
project. Some DataCite queries timed out. The latest update returned by
the arXiv search was dated 18 December, leaving later coverage uncertain.

**Coverage on 25 December 2026.** The rStation title scan reached paper 448,
including nine additions after 439. The GitHub search sampled 100 recently
updated repositories. Selected papers, revisions and cited results received
closer inspection. X visibility was partial, and broad DataCite searches
timed out intermittently. Author and individual record lookups supplemented
the search. Absence from this guide is weak evidence about priority.
