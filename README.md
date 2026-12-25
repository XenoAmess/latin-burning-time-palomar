# Parallel Completion Times of Minimum Lazy Burning Sets in Elementary Abelian Group Tables

Lean proofs for [Jin Xu, preprint v2](https://doi.org/10.5281/zenodo.25626343).
The [version record](paper-release.json) identifies the paper and the
[license](LICENSE) covers this proof repository.

## What is compared

The 74 project modules rooted at [Burning.lean](Burning.lean) are the
unmodified Lean sources from the v2 ZIP. The [solution](Solution.lean)
imports them. The [challenge](Challenge.lean) imports only Mathlib.
It restates the definitions with their bodies and the 214 public theorems
with one intentional proof placeholder per target. The two modules are
compiled separately. No proof imports the challenge. The [configuration](comparator.json)
selects all these theorems, including the 168 distinct proof entry points in
the statement index and 46 further supporting statements.

The [revision module](Burning/Revised.lean) verifies the two substitutions
in the example at 13 and the shorter argument at 11.

Start with [the simultaneous update](Burning/Basic.lean). The copies of the
additive group represent rows, columns and negated symbols. The seeds are
present at time zero. An arithmetic deadline n corresponds to completion by
round n+1. The proof of the deadline test passes through signed coordinate
sums and a separation argument. The [time statements](Burning/Times.lean)
link the test back to the original sets, in both directions.

For Theorem A see [Optimal.lean](Burning/Optimal.lean). Nearest first minimizes
time and then counts the fewest transfers between the parts of a balanced
plan. The rank is positive. The lower-bound family concerns primes congruent
to 13 modulo 192 and arbitrarily large ranks for each such prime. The exact
example and the reduced deadline test are in [Reduced.lean](Burning/Reduced.lean).
The [finite search](Burning/Repeat.lean) ranges over all ranks for a fixed prime.
The comparison covers the stated mathematics. Relating the statements to the
text, evaluating experimental software and assessing novelty require separate
review.

## Reproduction

Use the version in lean-toolchain and the locked dependencies. Run the
following commands in a clean checkout on Linux with bubblewrap available.

    lake exe cache get
    lake build Solution Challenge
    lake comparator --json

The manual workflow runs the full Palomar mechanical preflight for a specified
commit of this repository. A preflight does not create a registry entry.

## Paper to Lean index

All names belong to the Burning namespace. Group IDs follow the v2 ZIP.
A theorem can support more than one group.

| ID | Location | Proof entry points |
|---|---|---|
| T1 | Proposition 4 and §2.1 | `full_iff_liftSeed_span`, `finrank_lift`, `full_card_ge`, `seedBasis_apply`, `minimum_size`, `realizeAB`, `realize`, `two_cards`, `allocation_times`, `full_deadline`, `sorted_times`, `unsatisfied_zero` |
| T2 | Theorem 8 and §3 | `burn_coords`, `covers_supply`, `dual`, `check_of_peak`, `supply_iff`, `allSupply_pos`, `allSupply_empty`, `full_supply`, `full_deadline` |
| T3 | Theorem 2, §§7.1–7.2 | `binary_slots_iff`, `weight_iff`, `covers_good`, `good_pos_iff`, `empty_good_iff`, `binary_deadline`, `binary_check`, `binary_floors`, `binary_fast`, `balanced_can_iff`, `concentrated_can_iff`, `all_can_iff` |
| T4 | Theorem 2, §7.3 | `three_local`, `ternary_local_iff`, `ternary_iff`, `three_empty_iff`, `ternary_check`, `balanced_threeCan_iff`, `concentrated_threeCan_iff`, `all_threeCan_iff`, `ternary_fast`, `ternary_gap` |
| T5 | Theorem 2, §7.2 | `binary_spectrum`, `spectrum_iff`, `spectrum_width`, `spectrum_between`, `spectrum_middle`, `sharp_spectrum`, `nine_spectrum`, `nine_fastest` |
| T6 | Theorem 3 and §6 | `familyU_strict`, `family_power`, `family_coeff`, `eleven_pass`, `eleven_fail`, `family_pass`, `family_fail`, `earlier_impossible`, `imbalanced`, `next_eleven`, `eleven_times`, `move_seed`, `eleven_transfer`, `revised_preceding`, `revised_following`, `revised_five_columns` |
| T7 | Theorem 1, Proposition 9, §§3.2 and 8 | `height_mono`, `height_shift`, `height_neg`, `height_neg_one`, `height_step`, `empty_deadline`, `slow_mono`, `slowest`, `every_deadline` |
| T8 | Theorem 1, §§1.2 and 3.1 | `full_deadline`, `some_deadline`, `every_deadline`, `saturation`, `exact_succ_iff`, `full_mono`, `allocation_count`, `allCheck_iff_paired`, `check_iff_paired`, `pairMax_spec`, `PairTest.iff_triples`, `ceilBound_le`, `scan_cubic`, `slowest` |
| L5 | Lemma 5 and §2.2 | `diag_succ`, `off_succ`, `diag_parity`, `diag_add_two_off`, `burn_step`, `frontier`, `slots_iff`, `eval_iff`, `signed_units_iff`, `burn_coords` |
| L6 | Lemma 6 and §2.3 | `cost_iff`, `peak_exists`, `supply_iff` |
| L7 | Lemma 7 and §3 | `topLine_bound`, `topLine_attain`, `topLine_z_bound`, `topLine_z_attain`, `height_spec` |
| L10 | Lemma 14, §§3.2 and 8 | `slow_positive`, `ht_upper`, `ht_lower`, `ht_one`, `halfProd_bounds`, `le_halfProd`, `small_budget`, `large_budget`, `topLine_scaled_bounds` |
| E1 | §1, motivating example | `binary_rank_one`, `rank_one_example` |
| E2 | §3.1, arithmetic conventions | `power_log`, `scalar_inputs`, `scalar_step`, `scalar_width` |
| T9 | Theorem A and §1.1 | `distance_eq`, `distance_bounds`, `nearest_exists`, `distances_iff`, `nearest_times`, `close_to_balance`, `sorted_times`, `allocation_times` |
| L11 | Lemma 10 and §4 | `scale_cases`, `scale_eq`, `scale_pos`, `slopes_max`, `slopes_gap`, `positive_obstruction`, `empty_window`, `balance_gap`, `safe_slopes`, `balanced_win`, `deadline_window` |
| L12 | Lemma 11 and §4.1 | `tight_iff_facets`, `tight_iff_three` |
| T10 | Theorem 12 and §§4.1–4.2 | `gap_margin`, `individual_margin`, `critical_ranges`, `critical_necessary`, `critical_deadline`, `critical_nine`, `twenty_seven`, `nearby_count`, `next_balanced`, `no_earlier` |
| T11 | Corollary 13 and §4.2 | `ten_totals`, `positive_window`, `center_eventually`, `large_total`, `repeat_center`, `repeat_critical`, `repeat_distances`, `power_cycle`, `finite_search` |
| T12 | Theorem A, §§5.1–5.3 | `large_progression`, `large_phase`, `phase_bounds`, `tight_iff_faces`, `sharp_loss`, `sharp_win`, `phase_distance_lower`, `phase_distance_upper`, `sharp_distance`, `infinitely_many_ranks`, `linear_distance`, `nearest_times` |
| E3 | §§1.1, 4.1 and 5, example | `thirteen_example`, `nearest_times`, `allocation_times`, `worked_thirteen` |

## Additional proof lemmas by module

- [Burning.Basis](Burning/Basis.lean) — `lift_burn_mem`, `liftSeed_span`, `two_of_span`, `two_of_full`, `full_of_liftSeed_span`
- [Burning.Units](Burning/Units.lean) — `units_iff`
- [Burning.Transport](Burning/Transport.lean) — `sum_slots`
- [Burning.Frontier](Burning/Frontier.lean) — `burn_eq_univ_iff`
- [Burning.Slots](Burning/Slots.lean) — `split_union_iff`
- [Burning.Residues](Burning/Residues.lean) — `valid_iff`, `allSupply_any`, `rotate_supply`
- [Burning.Peak](Burning/Peak.lean) — `Peak.unique`, `line_concave`, `active_adj`, `active_between`
- [Burning.Extrema](Burning/Extrema.lean) — `balanced_allocation`, `concentrated_allocation`, `can_lower_bound`, `can_upper_bound`, `exists_can_iff`
- [Burning.Criterion](Burning/Criterion.lean) — `full_rotate`
- [Burning.Weight](Burning/Weight.lean) — `wt_le`, `wt_eq_sum_val`, `wt_sum`, `exists_wt`
- [Burning.Spectrum](Burning/Spectrum.lean) — `can_mono`, `onTime_succ_iff`
- [Burning.TernaryEnds](Burning/TernaryEnds.lean) — `threeCan_lower_bound`, `threeCan_upper_bound`, `exists_threeCan_iff`
- [Burning.HeightMono](Burning/HeightMono.lean) — `height_bound`, `height_attain`
- [Burning.SmallHeight](Burning/SmallHeight.lean) — `ht_two_lower`, `ht_three_lower`, `gt_three_lower`, `ht_four_lower`, `ht_five_lower`, `ht_five_five`, `ht_seven_five`
- [Burning.HeightBounds](Burning/HeightBounds.lean) — `ht_coarse`
- [Burning.Family](Burning/Family.lean) — `expand_allCheck`
- [Burning.Paired](Burning/Paired.lean) — `pair_nonempty`, `topLine_zero`
- [Burning.Pair](Burning/Pair.lean) — `rebalance_pair`
- [Burning.Smooth](Burning/Smooth.lean) — `smooth`
