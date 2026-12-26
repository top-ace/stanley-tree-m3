# A guide to the Homogeneous Factor Theorem

The [paper map](PAPER_MAP.md) gives the statement-level correspondence. Use the [index](THEOREMS.md) for the exact location of a declaration.

1. The rooted tree model uses multisets of children. Weighted substitution sends each variable of index i to itself times the i-th power of the scale. The ambient ring admits index zero. The divisibility argument excludes that index and `index_of_dvd` constructs the largest positive index.
2. The reduction passes to two disjoint multisets of trees. For indices through four, the eight explicit rows have Bézout witnesses modulo 101. None of the Python calculations is imported into Lean.
3. For a large child the proof uses affine restrictions and reflection. The equality case is handled separately. For a smaller child valuations compare dominant terms and algebraic elimination forces nearby parameters to agree. See [Eliminant](StanleyM3/HFT/Eliminant.lean) and [ForceEquality](StanleyM3/HFT/ForceEquality.lean). The formal proof avoids analytic Puiseux expansions.
4. `all_indices` closes the remaining case using the resultant. `primitive_sign` identifies the two integral representatives up to sign. The graph interface transports the theorem and the noncollinearity of the two weight profiles to rooted finite trees.

## Selected declarations



| Namespace | Results |
|---|---|
| `StanleyM3.RTree` | `P_eq`, `Q_eq`, `U_pure`, `Q_monic_linear`, `Q_prime`, `Q_irreducible`, `D_eq`, `D_degree`, `D_monic`, `L_eq`, `L_degree`, `L_monic`, `forest_injective`, `P_injective`, `Q_injective` |
| `StanleyM3.HFT` | `bags`, `D_dvd_B`, `column_rec`, `column_lead`, `column_eval`, `primitive_factor`, `gauss_dvd`, `exclude_gauss`, `Row.exclude`, `small`, `hft_small` |
| `StanleyM3.HFT.Cert` | `bezout1`, `bezout2`, `bezout3`, `bezout4`, `bezout5`, `bezout6`, `bezout7`, `bezout8` |
| `StanleyM3.HFT.Small` | `class4`, `row1` through `row8` |
| `StanleyM3.HFT` | `Affine.orbits`, `Affine.mod8_injective`, `Galois.degree_orbit`, `orbits`, `phi_screen`, `directions`, `direction_classes`, `WeightFace.upper_degree`, `directions_at_infinity`, `resultant_exponent_neg` |
| `StanleyM3.HFT` | `unused`, `missingHFT`, `noaffine`, `parameters`, `bag_parameters`, `reflection`, `noquad`, `balanced`, `secondary_index`, `remaining` |
| `StanleyM3.HFT` | `separateHFT`, `irrdiff`, `scale`, `reverse`, `resultant`, `all_indices`, `pure_coeff_U`, `primitive_sign`, `theorem_HFT`, `noncol` |
| `StanleyM3.HFT.Low` | `choose_branch`, `row_gap`, `force_equal`, `class_bound`, `Frame.transfer`, `Frame.realise`, `Frame.impossible`, `distinct_lifts`, `matched_multiplicity`, `resultant_vanish` |
| `StanleyM3.Cuts` | `cut_sum`, `cut_complete`, `graph_cut_sum`, `cutP_eq_iff_iso`, `graph_HFT`, `graph_noncol` |
