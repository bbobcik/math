import Profile.Haar
import Profile.Sharp
import Profile.Higher
import Profile.Variance
import Profile.ConditionalTable
import Profile.Moments
import Profile.Forward
import Profile.Infinite
import Profile.Visits
import Profile.Cycle

/-!
# Uniform exact-depth limits and odd counts in pruned 3x+1 trees

This is the public import for the paper. All names below live in
`Collatz.Profile`, except the upstream `ApplegateLagarias.countStar`
and the estimate `Collatz.Marked.marked_estimate`.

* Level sizes. `uniform_profile` and `root_one` use the forward iterate
  with one halving per tick. The two comparisons in `extremal_limit`
  use `class_limit` to identify the class function at precision n+1.
  The endpoints are positive and distinct by `separated`. On the compact
  group of 3-adic units see `continuous_profiles`, `attained`,
  `class_integral` and `normalized_density`.
* Distributions. `bin_words` reads each bin as an explicit path count.
  `bin_forward` counts the same bin on forward integer orbits.
  `binomial` identifies the independent comparison. `sum_law` and
  `local_law` include the extra terminal bin of the signed correction.
  `first_equation` follows the signed first moment through both children.
  `mean_eq`, `uniform_shift` and `sharp_law` give the mean and total
  variation. `doubling_pair` and `sharp_pairs` supply a fixed witness
  for every pair x, 2x with x congruent to 1 modulo 3. The relative bound
  and occupancy in the central window are in `relative_law`.
  For higher orders see `coefficient_limit`, `continuous_coefficient`,
  `higher_law` and `variance_law`.
* Running counts. `path_table` gives one joint law with both marginals
  and a tail estimate simultaneous in the threshold. `late_agreement`
  also bounds the last unequal block. The joint law in `real_moments`
  has the tail estimate and all fixed positive real moment bounds.
  For the infinite experiment, `infinite_coupling` uses one
  probability measure on pairs of streams. Its tree marginal is given
  by `prefixMass`. For a prescribed final total, `conditional_table`
  has two uniform marginals, one over the legal words with that
  total and one over the full binomial class.
* Returning to 1. `power_visit` and `hits_pos` give a first visitor
  at every depth. `visits_add`, `first_fraction` and `first_ratio`
  distinguish first visits from arbitrary exact-depth visits.
  `first_bin` and `first_mean` give the law and the mean under this restriction.

The main reductions are `blocks` for signed history tests, `one_step`
for count histograms and `grid_bound` for successive history laws.
The README gives the proof order and the limits of this supplement.
-/
