module
import StanleyM3
open StanleyM3.RTree
#print axioms StanleyM3.bagQPF
#print axioms node_children
#print axioms children_node
#print axioms fold_node
#print axioms StanleyM3.RTree.induction
#print axioms order_node
#print axioms order_pos
#print axioms total_zero
#print axioms total_cons
#print axioms order_le_total
#print axioms child_lt
open StanleyM3
#print axioms wt_p
#print axioms wt_one
#print axioms layer_mul_p
#print axioms layer_pure
#print axioms layer_below
#print axioms expand
#print axioms below_of_degree
#print axioms complete_pure
#print axioms subst_at
#print axioms subst_ne
#print axioms Below.subst_eq
#print axioms shift_inverse
#print axioms prime_linear
#print axioms StanleyM3.RTree.fold_order
#print axioms StanleyM3.RTree.P_eq
#print axioms StanleyM3.RTree.P_node
#print axioms StanleyM3.RTree.forest_zero
#print axioms StanleyM3.RTree.forest_cons
#print axioms StanleyM3.RTree.Q_eq
#print axioms StanleyM3.RTree.U_pure
#print axioms StanleyM3.RTree.wt_Q
#print axioms StanleyM3.RTree.forest_bound_aux
#print axioms StanleyM3.RTree.bounds
#print axioms StanleyM3.RTree.forest_bound
#print axioms StanleyM3.RTree.P_degree
#print axioms StanleyM3.RTree.P_zero
#print axioms StanleyM3.RTree.Q_ne_zero
#print axioms StanleyM3.RTree.U_top
#print axioms StanleyM3.RTree.Q_monic_linear
#print axioms StanleyM3.RTree.Q_prime
#print axioms StanleyM3.RTree.Q_irreducible
#print axioms StanleyM3.RTree.D_eq
#print axioms StanleyM3.RTree.D_coeff
#print axioms StanleyM3.RTree.D_monic
#print axioms StanleyM3.RTree.D_degree
#print axioms StanleyM3.RTree.forest_D
#print axioms StanleyM3.RTree.L_eq
#print axioms StanleyM3.RTree.L_degree
#print axioms StanleyM3.RTree.L_monic
#print axioms StanleyM3.RTree.P_congr
#print axioms StanleyM3.RTree.partner
#print axioms StanleyM3.RTree.forest_injective
#print axioms StanleyM3.RTree.P_injective
#print axioms StanleyM3.RTree.Q_injective

#print axioms StanleyM3.HFT.Factor.layer_dvd
#print axioms StanleyM3.HFT.Factor.not_dvd_Q
#print axioms StanleyM3.HFT.Factor.lower
#print axioms StanleyM3.HFT.unchanged
#print axioms StanleyM3.HFT.Factor.high
#print axioms StanleyM3.HFT.residue_eq
#print axioms StanleyM3.HFT.residue_zero
#print axioms StanleyM3.HFT.Factor.grading
#print axioms StanleyM3.HFT.Factor.partner
#print axioms StanleyM3.HFT.forest_low
#print axioms StanleyM3.HFT.total_pos
#print axioms StanleyM3.HFT.reduce
#print axioms StanleyM3.HFT.cut_p
#print axioms StanleyM3.HFT.cut_wt
#print axioms StanleyM3.HFT.cut_complete
#print axioms StanleyM3.HFT.cut_P
#print axioms StanleyM3.HFT.Factor.base_domain
#print axioms StanleyM3.HFT.Factor.isField
#print axioms StanleyM3.HFT.Factor.toK_zero
#print axioms StanleyM3.HFT.Factor.toK_self
#print axioms StanleyM3.HFT.Reduced.D_eq
#print axioms StanleyM3.HFT.U_irreducible
#print axioms StanleyM3.HFT.bags

#print axioms StanleyM3.HFT.Cert.char101
#print axioms StanleyM3.HFT.Cert.bezout1
#print axioms StanleyM3.HFT.Cert.coprime1
#print axioms StanleyM3.HFT.Cert.bezout2
#print axioms StanleyM3.HFT.Cert.coprime2
#print axioms StanleyM3.HFT.Cert.bezout3
#print axioms StanleyM3.HFT.Cert.coprime3
#print axioms StanleyM3.HFT.Cert.bezout4
#print axioms StanleyM3.HFT.Cert.coprime4
#print axioms StanleyM3.HFT.Cert.bezout5
#print axioms StanleyM3.HFT.Cert.coprime5
#print axioms StanleyM3.HFT.Cert.bezout6
#print axioms StanleyM3.HFT.Cert.coprime6
#print axioms StanleyM3.HFT.Cert.bezout7
#print axioms StanleyM3.HFT.Cert.coprime7
#print axioms StanleyM3.HFT.Cert.bezout8
#print axioms StanleyM3.HFT.Cert.coprime8

#print axioms StanleyM3.HFT.derivative_cover
#print axioms StanleyM3.HFT.prime_in_forest
#print axioms StanleyM3.HFT.Supplies.covers
#print axioms StanleyM3.HFT.D_dvd_B

#print axioms StanleyM3.HFT.divisor_info
#print axioms StanleyM3.HFT.column_low
#print axioms StanleyM3.HFT.column_step
#print axioms StanleyM3.HFT.column_rec
#print axioms StanleyM3.HFT.column_bound
#print axioms StanleyM3.HFT.column_lead
#print axioms StanleyM3.HFT.column_map
#print axioms StanleyM3.HFT.column_eval
#print axioms StanleyM3.HFT.lift_coprime
#print axioms StanleyM3.HFT.exclude_row

#print axioms StanleyM3.HFT.inc_var
#print axioms StanleyM3.HFT.inc_injective
#print axioms StanleyM3.HFT.inc_vars
#print axioms StanleyM3.HFT.inc_below
#print axioms StanleyM3.HFT.low_injective
#print axioms StanleyM3.HFT.sample_var
#print axioms StanleyM3.HFT.Supplies.map
#print axioms StanleyM3.HFT.Row.exclude

#print axioms StanleyM3.HFT.Small.order1
#print axioms StanleyM3.HFT.Small.order2
#print axioms StanleyM3.HFT.Small.order3
#print axioms StanleyM3.HFT.Small.order4
#print axioms StanleyM3.HFT.Small.order5
#print axioms StanleyM3.HFT.Small.order6
#print axioms StanleyM3.HFT.Small.order7
#print axioms StanleyM3.HFT.Small.order8
#print axioms StanleyM3.HFT.Small.uncons
#print axioms StanleyM3.HFT.Small.forest0
#print axioms StanleyM3.HFT.Small.class1
#print axioms StanleyM3.HFT.Small.forest1
#print axioms StanleyM3.HFT.Small.class2
#print axioms StanleyM3.HFT.Small.forest2
#print axioms StanleyM3.HFT.Small.class3
#print axioms StanleyM3.HFT.Small.forest3
#print axioms StanleyM3.HFT.Small.class4

#print axioms StanleyM3.HFT.Small.U_of_L
#print axioms StanleyM3.HFT.Small.inc_z
#print axioms StanleyM3.HFT.Small.sample_z
#print axioms StanleyM3.HFT.Small.L1
#print axioms StanleyM3.HFT.Small.U1
#print axioms StanleyM3.HFT.Small.D1
#print axioms StanleyM3.HFT.Small.L2
#print axioms StanleyM3.HFT.Small.U2
#print axioms StanleyM3.HFT.Small.D2
#print axioms StanleyM3.HFT.Small.L3
#print axioms StanleyM3.HFT.Small.U3
#print axioms StanleyM3.HFT.Small.D3
#print axioms StanleyM3.HFT.Small.L4
#print axioms StanleyM3.HFT.Small.U4
#print axioms StanleyM3.HFT.Small.D4
#print axioms StanleyM3.HFT.Small.L5
#print axioms StanleyM3.HFT.Small.U5
#print axioms StanleyM3.HFT.Small.D5
#print axioms StanleyM3.HFT.Small.L6
#print axioms StanleyM3.HFT.Small.U6
#print axioms StanleyM3.HFT.Small.D6
#print axioms StanleyM3.HFT.Small.L7
#print axioms StanleyM3.HFT.Small.U7
#print axioms StanleyM3.HFT.Small.D7
#print axioms StanleyM3.HFT.Small.L8
#print axioms StanleyM3.HFT.Small.U8
#print axioms StanleyM3.HFT.Small.D8

#print axioms StanleyM3.HFT.Small.core1
#print axioms StanleyM3.HFT.Small.monic1
#print axioms StanleyM3.HFT.Small.deg1
#print axioms StanleyM3.HFT.Small.partners1
#print axioms StanleyM3.HFT.Small.bound1
#print axioms StanleyM3.HFT.Small.specL1
#print axioms StanleyM3.HFT.Small.specB1
#print axioms StanleyM3.HFT.Small.degree_preserved1
#print axioms StanleyM3.HFT.Small.columns1
#print axioms StanleyM3.HFT.Small.row1
#print axioms StanleyM3.HFT.Small.core2
#print axioms StanleyM3.HFT.Small.monic2
#print axioms StanleyM3.HFT.Small.deg2
#print axioms StanleyM3.HFT.Small.partners2
#print axioms StanleyM3.HFT.Small.bound2
#print axioms StanleyM3.HFT.Small.specL2
#print axioms StanleyM3.HFT.Small.specB2
#print axioms StanleyM3.HFT.Small.degree_preserved2
#print axioms StanleyM3.HFT.Small.columns2
#print axioms StanleyM3.HFT.Small.row2
#print axioms StanleyM3.HFT.Small.core3
#print axioms StanleyM3.HFT.Small.monic3
#print axioms StanleyM3.HFT.Small.deg3
#print axioms StanleyM3.HFT.Small.partners3
#print axioms StanleyM3.HFT.Small.bound3
#print axioms StanleyM3.HFT.Small.specL3
#print axioms StanleyM3.HFT.Small.specB3
#print axioms StanleyM3.HFT.Small.degree_preserved3
#print axioms StanleyM3.HFT.Small.columns3
#print axioms StanleyM3.HFT.Small.row3
#print axioms StanleyM3.HFT.Small.core4
#print axioms StanleyM3.HFT.Small.monic4
#print axioms StanleyM3.HFT.Small.deg4
#print axioms StanleyM3.HFT.Small.partners4
#print axioms StanleyM3.HFT.Small.bound4
#print axioms StanleyM3.HFT.Small.specL4
#print axioms StanleyM3.HFT.Small.specB4
#print axioms StanleyM3.HFT.Small.degree_preserved4
#print axioms StanleyM3.HFT.Small.columns4
#print axioms StanleyM3.HFT.Small.row4
#print axioms StanleyM3.HFT.Small.core5
#print axioms StanleyM3.HFT.Small.monic5
#print axioms StanleyM3.HFT.Small.deg5
#print axioms StanleyM3.HFT.Small.partners5
#print axioms StanleyM3.HFT.Small.bound5
#print axioms StanleyM3.HFT.Small.specL5
#print axioms StanleyM3.HFT.Small.specB5
#print axioms StanleyM3.HFT.Small.degree_preserved5
#print axioms StanleyM3.HFT.Small.columns5
#print axioms StanleyM3.HFT.Small.row5
#print axioms StanleyM3.HFT.Small.core6
#print axioms StanleyM3.HFT.Small.monic6
#print axioms StanleyM3.HFT.Small.deg6
#print axioms StanleyM3.HFT.Small.partners6
#print axioms StanleyM3.HFT.Small.bound6
#print axioms StanleyM3.HFT.Small.specL6
#print axioms StanleyM3.HFT.Small.specB6
#print axioms StanleyM3.HFT.Small.degree_preserved6
#print axioms StanleyM3.HFT.Small.columns6
#print axioms StanleyM3.HFT.Small.row6
#print axioms StanleyM3.HFT.Small.core7
#print axioms StanleyM3.HFT.Small.monic7
#print axioms StanleyM3.HFT.Small.deg7
#print axioms StanleyM3.HFT.Small.partners7
#print axioms StanleyM3.HFT.Small.bound7
#print axioms StanleyM3.HFT.Small.specL7
#print axioms StanleyM3.HFT.Small.specB7
#print axioms StanleyM3.HFT.Small.degree_preserved7
#print axioms StanleyM3.HFT.Small.columns7
#print axioms StanleyM3.HFT.Small.row7
#print axioms StanleyM3.HFT.Small.core8
#print axioms StanleyM3.HFT.Small.monic8
#print axioms StanleyM3.HFT.Small.deg8
#print axioms StanleyM3.HFT.Small.partners8
#print axioms StanleyM3.HFT.Small.bound8
#print axioms StanleyM3.HFT.Small.specL8
#print axioms StanleyM3.HFT.Small.specB8
#print axioms StanleyM3.HFT.Small.degree_preserved8
#print axioms StanleyM3.HFT.Small.columns8
#print axioms StanleyM3.HFT.Small.row8
#print axioms StanleyM3.HFT.Bags.swap
#print axioms StanleyM3.HFT.small_left
#print axioms StanleyM3.HFT.small
#print axioms StanleyM3.HFT.hft_small

#print axioms StanleyM3.HFT.primitive_factor
#print axioms StanleyM3.HFT.gauss_dvd
#print axioms StanleyM3.HFT.gauss_exclude
#print axioms StanleyM3.HFT.exclude_gauss

#print axioms StanleyM3.HFT.phi3
#print axioms StanleyM3.HFT.phi6
#print axioms StanleyM3.HFT.phi8
#print axioms StanleyM3.HFT.phi24
#print axioms StanleyM3.HFT.odd_phi
#print axioms StanleyM3.HFT.half_phi
#print axioms StanleyM3.HFT.phi_screen

#print axioms StanleyM3.HFT.phi_cases
#print axioms StanleyM3.HFT.directions
#print axioms StanleyM3.HFT.Direction.degree_lt_twice
#print axioms StanleyM3.HFT.resultant_exponent_neg
#print axioms StanleyM3.HFT.adjacent_outside
#print axioms StanleyM3.HFT.Direction.no_small_pair

#print axioms StanleyM3.HFT.Affine.act_mul
#print axioms StanleyM3.HFT.Affine.act_one
#print axioms StanleyM3.HFT.Affine.act_injective
#print axioms StanleyM3.HFT.Affine.reduce_act
#print axioms StanleyM3.HFT.Affine.reduce_a
#print axioms StanleyM3.HFT.Affine.fixes_pow
#print axioms StanleyM3.HFT.Affine.dvd_of_gcd
#print axioms StanleyM3.HFT.Affine.comparable
#print axioms StanleyM3.HFT.Affine.local_orbit

#print axioms StanleyM3.HFT.Affine.cyclic_order
#print axioms StanleyM3.HFT.Affine.sign_bound
#print axioms StanleyM3.HFT.Affine.large_order
#print axioms StanleyM3.HFT.Affine.least_prime_split

#print axioms StanleyM3.HFT.Affine.crt_pair
#print axioms StanleyM3.HFT.Affine.card_pair
#print axioms StanleyM3.HFT.Affine.orbit_product
#print axioms StanleyM3.HFT.Affine.primary_step
#print axioms StanleyM3.HFT.Affine.orbits

#print axioms StanleyM3.HFT.Affine.four_order
#print axioms StanleyM3.HFT.Affine.reduce_reduce
#print axioms StanleyM3.HFT.Affine.four_orbit
#print axioms StanleyM3.HFT.Affine.four_card
#print axioms StanleyM3.HFT.Affine.mod8_injective

#print axioms StanleyM3.HFT.Galois.val_inj
#print axioms StanleyM3.HFT.Galois.val_pow
#print axioms StanleyM3.HFT.Galois.shift_exists
#print axioms StanleyM3.HFT.Galois.transform
#print axioms StanleyM3.HFT.Galois.images_eq
#print axioms StanleyM3.HFT.Galois.images_card
#print axioms StanleyM3.HFT.Galois.rep_val
#print axioms StanleyM3.HFT.Galois.multiplier_bound
#print axioms StanleyM3.HFT.Galois.orbit_bound
#print axioms StanleyM3.HFT.Galois.degree_orbit

#print axioms StanleyM3.HFT.irr_adjoin
#print axioms StanleyM3.HFT.cyclotomic_pure
#print axioms StanleyM3.HFT.orbits

#print axioms StanleyM3.HFT.adjacent_degree
#print axioms StanleyM3.HFT.two_classes
#print axioms StanleyM3.HFT.direction_classes

#print axioms StanleyM3.HFT.Unused.scale_C
#print axioms StanleyM3.HFT.Unused.scale_S
#print axioms StanleyM3.HFT.Unused.top_mul
#print axioms StanleyM3.HFT.Unused.top_dvd
#print axioms StanleyM3.HFT.Unused.top_formula
#print axioms StanleyM3.HFT.Unused.top_difference
#print axioms StanleyM3.HFT.Unused.no_product
#print axioms StanleyM3.HFT.Unused.nonvanishing

#print axioms StanleyM3.HFT.Unused.algebraic_eval
#print axioms StanleyM3.HFT.Unused.solve_parameter
#print axioms StanleyM3.HFT.Unused.lift_dvd
#print axioms StanleyM3.HFT.Unused.step

#print axioms StanleyM3.HFT.Unused.independent_of_factor
#print axioms StanleyM3.HFT.Unused.low_mem
#print axioms StanleyM3.HFT.Unused.coord_apply
#print axioms StanleyM3.HFT.Unused.independent_variable

#print axioms StanleyM3.HFT.Unused.cut_core
#print axioms StanleyM3.HFT.Unused.cut_tree
#print axioms StanleyM3.HFT.Unused.cut_coeff
#print axioms StanleyM3.HFT.Unused.core_inj
#print axioms StanleyM3.HFT.Unused.core_zero
#print axioms StanleyM3.HFT.Unused.U_range
#print axioms StanleyM3.HFT.Unused.split_completion
#print axioms StanleyM3.HFT.Unused.core_coord
#print axioms StanleyM3.HFT.Unused.core_diff_ne
#print axioms StanleyM3.HFT.Unused.pair_good
#print axioms StanleyM3.HFT.Unused.pair_eval
#print axioms StanleyM3.HFT.Unused.pair_product
#print axioms StanleyM3.HFT.Unused.tree_step

#print axioms StanleyM3.HFT.Unused.data_swap
#print axioms StanleyM3.HFT.Unused.short_of_max
#print axioms StanleyM3.HFT.Unused.alg_left
#print axioms StanleyM3.HFT.Unused.alg_max
#print axioms StanleyM3.HFT.Unused.descend_one
#print axioms StanleyM3.HFT.Unused.common

#print axioms StanleyM3.HFT.Unused.core_coeff
#print axioms StanleyM3.HFT.Unused.translated_eq
#print axioms StanleyM3.HFT.Unused.conclude
#print axioms StanleyM3.HFT.Unused.from_bags
#print axioms StanleyM3.HFT.Unused.char_zero
#print axioms StanleyM3.HFT.unused
#print axioms StanleyM3.HFT.High.shape
#print axioms StanleyM3.HFT.High.short_missing
#print axioms StanleyM3.HFT.High.upper_order
#print axioms StanleyM3.HFT.High.unique_child
#print axioms StanleyM3.HFT.High.cut_nested
#print axioms StanleyM3.HFT.High.monic_A
#print axioms StanleyM3.HFT.High.deg_A
#print axioms StanleyM3.HFT.High.completion_sum
#print axioms StanleyM3.HFT.High.remove_top
#print axioms StanleyM3.HFT.High.split_core
#print axioms StanleyM3.HFT.High.split_U
#print axioms StanleyM3.HFT.High.splitD
#print axioms StanleyM3.HFT.High.missing_form
#print axioms StanleyM3.HFT.High.child_form

#print axioms StanleyM3.HFT.High.bar_p
#print axioms StanleyM3.HFT.High.aug_p
#print axioms StanleyM3.HFT.High.aug_cut
#print axioms StanleyM3.HFT.High.jet_C
#print axioms StanleyM3.HFT.High.jet_X
#print axioms StanleyM3.HFT.High.jet_zero
#print axioms StanleyM3.HFT.High.lin_add
#print axioms StanleyM3.HFT.High.lin_sub
#print axioms StanleyM3.HFT.High.lin_X
#print axioms StanleyM3.HFT.High.lin_one
#print axioms StanleyM3.HFT.High.lin_zero
#print axioms StanleyM3.HFT.High.lin_C
#print axioms StanleyM3.HFT.High.lin_mul
#print axioms StanleyM3.HFT.High.coeff_lin
#print axioms StanleyM3.HFT.High.degree_lin
#print axioms StanleyM3.HFT.High.aug_U
#print axioms StanleyM3.HFT.High.aug_D
#print axioms StanleyM3.HFT.High.aug_L
#print axioms StanleyM3.HFT.High.bar_zero
#print axioms StanleyM3.HFT.High.linear_U
#print axioms StanleyM3.HFT.High.linear_cut_U
#print axioms StanleyM3.HFT.High.linear_D
#print axioms StanleyM3.HFT.High.linear_L
#print axioms StanleyM3.HFT.High.aug_forest
#print axioms StanleyM3.HFT.High.linear_forest
#print axioms StanleyM3.HFT.High.linear_core_low
#print axioms StanleyM3.HFT.High.linear_A
#print axioms StanleyM3.HFT.High.linear_missing
#print axioms StanleyM3.HFT.High.linear_present
#print axioms StanleyM3.HFT.High.linear_gap

#print axioms StanleyM3.HFT.High.LowPoly.add
#print axioms StanleyM3.HFT.High.LowPoly.sub
#print axioms StanleyM3.HFT.High.LowPoly.mul
#print axioms StanleyM3.HFT.High.LowPoly.coeff
#print axioms StanleyM3.HFT.High.Gap.add
#print axioms StanleyM3.HFT.High.Gap.degree
#print axioms StanleyM3.HFT.High.mul_coeff_bound
#print axioms StanleyM3.HFT.High.Ratio.add
#print axioms StanleyM3.HFT.High.Ratio.degree

#print axioms StanleyM3.HFT.High.coord_zero
#print axioms StanleyM3.HFT.High.coord_deg
#print axioms StanleyM3.HFT.High.value_ne
#print axioms StanleyM3.HFT.High.realizes_add
#print axioms StanleyM3.HFT.High.realizes_sum
#print axioms StanleyM3.HFT.High.trace_exclusion
#print axioms StanleyM3.HFT.High.trace_match

#print axioms StanleyM3.HFT.High.low_A
#print axioms StanleyM3.HFT.High.silence
#print axioms StanleyM3.HFT.High.high_coeff
#print axioms StanleyM3.HFT.High.num_le
#print axioms StanleyM3.HFT.High.aug_A
#print axioms StanleyM3.HFT.High.aug_theta
#print axioms StanleyM3.HFT.High.low_theta
#print axioms StanleyM3.HFT.High.constant_den
#print axioms StanleyM3.HFT.High.present_ratio
#print axioms StanleyM3.HFT.High.translated_same
#print axioms StanleyM3.HFT.High.missing_pair
#print axioms StanleyM3.HFT.High.smaller_pair
#print axioms StanleyM3.HFT.High.matching_pair

#print axioms StanleyM3.HFT.High.specialize_C
#print axioms StanleyM3.HFT.High.specialize_X
#print axioms StanleyM3.HFT.High.specialize_extend
#print axioms StanleyM3.HFT.High.transfer
#print axioms StanleyM3.HFT.High.coord_back
#print axioms StanleyM3.HFT.High.candidate_low
#print axioms StanleyM3.HFT.High.match_at
#print axioms StanleyM3.HFT.High.realizes_match
#print axioms StanleyM3.HFT.High.assemble
#print axioms StanleyM3.HFT.High.trace_product

#print axioms StanleyM3.HFT.High.difference_dvd
#print axioms StanleyM3.HFT.High.missing_left
#print axioms StanleyM3.HFT.High.missing_constant
#print axioms StanleyM3.HFT.High.missing
#print axioms StanleyM3.HFT.missingHFT
#print axioms StanleyM3.HFT.High.barred_monic
#print axioms StanleyM3.HFT.High.barred_deg
#print axioms StanleyM3.HFT.High.barred_irr
#print axioms StanleyM3.HFT.High.barred_eq
#print axioms StanleyM3.HFT.High.stripped_eq
#print axioms StanleyM3.HFT.High.barred_injective
#print axioms StanleyM3.HFT.High.bar_completion
#print axioms StanleyM3.HFT.High.barred_values
#print axioms StanleyM3.HFT.High.same_bar_U

#print axioms StanleyM3.HFT.High.low_equal
#print axioms StanleyM3.HFT.High.specialize_scalar
#print axioms StanleyM3.HFT.High.oneX_ne
#print axioms StanleyM3.HFT.High.stripped_ne
#print axioms StanleyM3.HFT.High.stripped_nonconstant
#print axioms StanleyM3.HFT.High.barred_whole
#print axioms StanleyM3.HFT.High.barred_max

#print axioms StanleyM3.HFT.High.D_decompose
#print axioms StanleyM3.HFT.High.slope_info
#print axioms StanleyM3.HFT.High.low_core
#print axioms StanleyM3.HFT.High.low_upper
#print axioms StanleyM3.HFT.High.low_whole
#print axioms StanleyM3.HFT.High.collide_whole
#print axioms StanleyM3.HFT.High.diff_degree
#print axioms StanleyM3.HFT.High.slope_diff
#print axioms StanleyM3.HFT.High.delta_formula
#print axioms StanleyM3.HFT.High.upper_same
#print axioms StanleyM3.HFT.High.collide_max

#print axioms StanleyM3.HFT.High.line_at
#print axioms StanleyM3.HFT.High.root_map
#print axioms StanleyM3.HFT.High.root_line
#print axioms StanleyM3.HFT.High.linear_match

#print axioms StanleyM3.HFT.High.slope_active
#print axioms StanleyM3.HFT.High.collision
#print axioms StanleyM3.HFT.High.lift_back
#print axioms StanleyM3.HFT.High.line_exists

#print axioms StanleyM3.HFT.High.no_lines
#print axioms StanleyM3.HFT.High.forbid
#print axioms StanleyM3.HFT.High.child_required
#print axioms StanleyM3.HFT.noaffine
#print axioms StanleyM3.HFT.Place.Base.eq
#print axioms StanleyM3.HFT.Place.Base.small
#print axioms StanleyM3.HFT.Place.Base.large
#print axioms StanleyM3.HFT.Place.vanishing
#print axioms StanleyM3.HFT.Place.infinity
#print axioms StanleyM3.HFT.Place.polynomial_of_bounded

#print axioms StanleyM3.HFT.Place.bounded_coeff
#print axioms StanleyM3.HFT.Place.large_root
#print axioms StanleyM3.HFT.Place.value_zero
#print axioms StanleyM3.HFT.Place.curve_eval
#print axioms StanleyM3.HFT.Place.root_equation
#print axioms StanleyM3.HFT.Place.Shape.monic
#print axioms StanleyM3.HFT.Place.Shape.coeff_large
#print axioms StanleyM3.HFT.Place.Shape.growth
#print axioms StanleyM3.HFT.Place.Shape.cancellation
#print axioms StanleyM3.HFT.Place.Shape.drop

#print axioms StanleyM3.HFT.Place.Match.rates
#print axioms StanleyM3.HFT.Place.TopRate.bound
#print axioms StanleyM3.HFT.Place.TopRate.exact
#print axioms StanleyM3.HFT.Place.bounded_value
#print axioms StanleyM3.HFT.Place.incompatible
#print axioms StanleyM3.HFT.Place.not_all_top
#print axioms StanleyM3.HFT.Place.bounded_at_finite

#print axioms StanleyM3.HFT.Place.trans_root
#print axioms StanleyM3.HFT.Place.polynomial_rep
#print axioms StanleyM3.HFT.parameters
#print axioms StanleyM3.HFT.High.tree_curve
#print axioms StanleyM3.HFT.High.tree_shape
#print axioms StanleyM3.HFT.High.same_upper
#print axioms StanleyM3.HFT.High.den_bound
#print axioms StanleyM3.HFT.High.same_D
#print axioms StanleyM3.HFT.High.constant_sign

#print axioms StanleyM3.HFT.High.maximal_match
#print axioms StanleyM3.HFT.High.small_match
#print axioms StanleyM3.HFT.High.root_partner

#print axioms StanleyM3.HFT.High.whole_root
#print axioms StanleyM3.HFT.High.smaller_same
#print axioms StanleyM3.HFT.High.smaller_unique
#print axioms StanleyM3.HFT.High.child_exists
#print axioms StanleyM3.HFT.High.all_matches
#print axioms StanleyM3.HFT.High.root_parameters
#print axioms StanleyM3.HFT.High.no_small
#print axioms StanleyM3.HFT.bag_parameters
#print axioms StanleyM3.HFT.Branch.trivial_alg
#print axioms StanleyM3.HFT.Branch.unit_alg
#print axioms StanleyM3.HFT.Branch.near_chain
#print axioms StanleyM3.HFT.Branch.near_scale
#print axioms StanleyM3.HFT.Branch.near_value
#print axioms StanleyM3.HFT.Branch.near_pow
#print axioms StanleyM3.HFT.Branch.prod_lower
#print axioms StanleyM3.HFT.Branch.prod_upper
#print axioms StanleyM3.HFT.Branch.near_root
#print axioms StanleyM3.HFT.Branch.near_eval

#print axioms StanleyM3.HFT.Branch.Twin.add
#print axioms StanleyM3.HFT.Branch.Twin.mul
#print axioms StanleyM3.HFT.Branch.Twin.same
#print axioms StanleyM3.HFT.Branch.Twin.eval
#print axioms StanleyM3.HFT.Branch.Twin.value
#print axioms StanleyM3.HFT.Branch.invert_value

#print axioms StanleyM3.HFT.Branch.lower_cyclotomic
#print axioms StanleyM3.HFT.Branch.pure_power

#print axioms StanleyM3.HFT.Branch.leading
#print axioms StanleyM3.HFT.Branch.power_unit
#print axioms StanleyM3.HFT.Branch.smaller_power
#print axioms StanleyM3.HFT.Branch.root_size_le
#print axioms StanleyM3.HFT.Branch.approximate
#print axioms StanleyM3.HFT.Branch.direction
#print axioms StanleyM3.HFT.Branch.leading_match

#print axioms StanleyM3.HFT.Branch.Index.unit
#print axioms StanleyM3.HFT.Branch.Index.size
#print axioms StanleyM3.HFT.Branch.Index.same
#print axioms StanleyM3.HFT.Branch.Index.inject
#print axioms StanleyM3.HFT.Branch.Index.covers
#print axioms StanleyM3.HFT.Branch.Index.unique
#print axioms StanleyM3.HFT.Branch.indexing

#print axioms StanleyM3.HFT.Branch.poly_mem
#print axioms StanleyM3.HFT.Branch.curve_lift
#print axioms StanleyM3.HFT.Branch.reflect_root
#print axioms StanleyM3.HFT.Branch.step_two

#print axioms StanleyM3.HFT.Branch.degree_half
#print axioms StanleyM3.HFT.Branch.parity

#print axioms StanleyM3.HFT.Branch.edge_info
#print axioms StanleyM3.HFT.Branch.assemble
#print axioms StanleyM3.HFT.Branch.two_factors

#print axioms StanleyM3.HFT.Branch.Two.quadratic
#print axioms StanleyM3.HFT.Branch.coefficients
#print axioms StanleyM3.HFT.Branch.Quad.unique
#print axioms StanleyM3.HFT.Branch.Two.flip
#print axioms StanleyM3.HFT.Branch.oriented

#print axioms StanleyM3.HFT.High.tree_factors
#print axioms StanleyM3.HFT.High.reflect_family
#print axioms StanleyM3.HFT.reflection
#print axioms StanleyM3.HFT.Eliminate.L_add
#print axioms StanleyM3.HFT.Eliminate.L_sub
#print axioms StanleyM3.HFT.Eliminate.L_mul
#print axioms StanleyM3.HFT.Eliminate.L_C
#print axioms StanleyM3.HFT.Eliminate.L_one
#print axioms StanleyM3.HFT.Eliminate.L_tree
#print axioms StanleyM3.HFT.Eliminate.L_cut
#print axioms StanleyM3.HFT.Eliminate.lower_mono
#print axioms StanleyM3.HFT.Eliminate.lower_p
#print axioms StanleyM3.HFT.Eliminate.L_degree

#print axioms StanleyM3.HFT.Eliminate.Over.add
#print axioms StanleyM3.HFT.Eliminate.Over.sub
#print axioms StanleyM3.HFT.Eliminate.Over.mul
#print axioms StanleyM3.HFT.Eliminate.Over.const
#print axioms StanleyM3.HFT.Eliminate.Over.one
#print axioms StanleyM3.HFT.Eliminate.square_step
#print axioms StanleyM3.HFT.Eliminate.square_low

#print axioms StanleyM3.HFT.Eliminate.scalar_compare
#print axioms StanleyM3.HFT.Eliminate.compare_factors
#print axioms StanleyM3.HFT.Eliminate.form_map
#print axioms StanleyM3.HFT.Eliminate.Form.flip
#print axioms StanleyM3.HFT.Eliminate.Form.gap

#print axioms StanleyM3.HFT.Eliminate.Form.square
#print axioms StanleyM3.HFT.Eliminate.Form.over_diff
#print axioms StanleyM3.HFT.Eliminate.Form.centered

#print axioms StanleyM3.HFT.Eliminate.Side.nonzero
#print axioms StanleyM3.HFT.Eliminate.Side.normalize
#print axioms StanleyM3.HFT.Eliminate.Normal.value
#print axioms StanleyM3.HFT.Eliminate.Normal.product
#print axioms StanleyM3.HFT.Eliminate.opposite
#print axioms StanleyM3.HFT.Eliminate.square_completion

#print axioms StanleyM3.HFT.Eliminate.raw_map
#print axioms StanleyM3.HFT.Eliminate.coeff_sum
#print axioms StanleyM3.HFT.Eliminate.raw_bar
#print axioms StanleyM3.HFT.Eliminate.raw_derivative
#print axioms StanleyM3.HFT.Eliminate.square_vanish
#print axioms StanleyM3.HFT.Eliminate.square_zero
#print axioms StanleyM3.HFT.Eliminate.bar_contradiction
#print axioms StanleyM3.HFT.Eliminate.cut_raw
#print axioms StanleyM3.HFT.Eliminate.lift_square

#print axioms StanleyM3.HFT.Eliminate.cut_below
#print axioms StanleyM3.HFT.Eliminate.cut_high
#print axioms StanleyM3.HFT.Eliminate.theta_cut
#print axioms StanleyM3.HFT.Eliminate.high_aa
#print axioms StanleyM3.HFT.Eliminate.low_D
#print axioms StanleyM3.HFT.Eliminate.low_bb
#print axioms StanleyM3.HFT.Eliminate.Vertex.size
#print axioms StanleyM3.HFT.Eliminate.Vertex.slope
#print axioms StanleyM3.HFT.Eliminate.Vertex.flip
#print axioms StanleyM3.HFT.Eliminate.Vertex.sum_cap
#print axioms StanleyM3.HFT.Eliminate.Vertex.expand

#print axioms StanleyM3.HFT.Eliminate.bb_sub
#print axioms StanleyM3.HFT.Eliminate.M_comp
#print axioms StanleyM3.HFT.Eliminate.Link.diff
#print axioms StanleyM3.HFT.Eliminate.Link.cap
#print axioms StanleyM3.HFT.Eliminate.Vertex.theta
#print axioms StanleyM3.HFT.Eliminate.Link.positive
#print axioms StanleyM3.HFT.Eliminate.Link.degree
#print axioms StanleyM3.HFT.Eliminate.Link.low_lead
#print axioms StanleyM3.HFT.Eliminate.Link.side

#print axioms StanleyM3.HFT.Eliminate.shifted_cap
#print axioms StanleyM3.HFT.Eliminate.three_edges
#print axioms StanleyM3.HFT.Eliminate.first_root
#print axioms StanleyM3.HFT.Eliminate.root_sign

#print axioms StanleyM3.HFT.Eliminate.Both.flip
#print axioms StanleyM3.HFT.Eliminate.build_both
#print axioms StanleyM3.HFT.Eliminate.Both.partner
#print axioms StanleyM3.HFT.Eliminate.paired_impossible

#print axioms StanleyM3.HFT.Eliminate.no_family
#print axioms StanleyM3.HFT.noquad
#print axioms StanleyM3.HFT.Half.half_order
#print axioms StanleyM3.HFT.Half.half_core
#print axioms StanleyM3.HFT.Half.scalar_low
#print axioms StanleyM3.HFT.Half.bisect
#print axioms StanleyM3.HFT.Half.slope_map
#print axioms StanleyM3.HFT.Half.bisect_curve
#print axioms StanleyM3.HFT.Half.bisect_shape

#print axioms StanleyM3.HFT.Half.equal_cores
#print axioms StanleyM3.HFT.Half.same_child
#print axioms StanleyM3.HFT.Half.slope_gap
#print axioms StanleyM3.HFT.Half.num_bound

#print axioms StanleyM3.HFT.Half.balanced_match
#print axioms StanleyM3.HFT.Half.all_balanced

#print axioms StanleyM3.HFT.Half.affine_value
#print axioms StanleyM3.HFT.Half.whole_factor
#print axioms StanleyM3.HFT.Half.match_too_small
#print axioms StanleyM3.HFT.Half.half_large
#print axioms StanleyM3.HFT.Half.all_no_line

#print axioms StanleyM3.HFT.Half.Phase.norm
#print axioms StanleyM3.HFT.Half.Phase.compare
#print axioms StanleyM3.HFT.Half.short_phase
#print axioms StanleyM3.HFT.Half.top_phase

#print axioms StanleyM3.HFT.Half.rem_degree
#print axioms StanleyM3.HFT.Half.small_lead
#print axioms StanleyM3.HFT.Half.bounded_phase

#print axioms StanleyM3.HFT.Half.split_mix
#print axioms StanleyM3.HFT.Half.trans_product
#print axioms StanleyM3.HFT.Half.slope_completion
#print axioms StanleyM3.HFT.Half.no_constant

#print axioms StanleyM3.HFT.Half.of_plain
#print axioms StanleyM3.HFT.Half.of_linear
#print axioms StanleyM3.HFT.Half.plain_form
#print axioms StanleyM3.HFT.Half.theta_low
#print axioms StanleyM3.HFT.Half.plain_high
#print axioms StanleyM3.HFT.Half.plain_pair
#print axioms StanleyM3.HFT.Half.mixed_pair
#print axioms StanleyM3.HFT.Half.mixed_all

#print axioms StanleyM3.HFT.Half.adjacent
#print axioms StanleyM3.HFT.Half.mixed_constant
#print axioms StanleyM3.HFT.Half.missing_algebraic

#print axioms StanleyM3.HFT.Half.exclude_whole
#print axioms StanleyM3.HFT.Half.plain_no_root
#print axioms StanleyM3.HFT.Half.coexist
#print axioms StanleyM3.HFT.Half.with_plain

#print axioms StanleyM3.HFT.Half.exclude
#print axioms StanleyM3.HFT.balanced
#print axioms StanleyM3.HFT.secondary_index
#print axioms StanleyM3.HFT.remaining

#print axioms StanleyM3.HFT.WeightFace.lattice
#print axioms StanleyM3.HFT.WeightFace.face_degree

#print axioms StanleyM3.HFT.WeightFace.initial_term
#print axioms StanleyM3.HFT.WeightFace.initial_sum
#print axioms StanleyM3.HFT.WeightFace.weighted_degree

#print axioms StanleyM3.HFT.WeightFace.width_map
#print axioms StanleyM3.HFT.WeightFace.Width.sub
#print axioms StanleyM3.HFT.WeightFace.Width.mul
#print axioms StanleyM3.HFT.WeightFace.width_child
#print axioms StanleyM3.HFT.WeightFace.width_forest
#print axioms StanleyM3.HFT.WeightFace.width_core

#print axioms StanleyM3.HFT.WeightFace.relation_degree
#print axioms StanleyM3.HFT.WeightFace.difference_relation
#print axioms StanleyM3.HFT.WeightFace.upper_of_partner

#print axioms StanleyM3.HFT.WeightFace.close_mul
#print axioms StanleyM3.HFT.WeightFace.close_monic
#print axioms StanleyM3.HFT.WeightFace.close_child
#print axioms StanleyM3.HFT.WeightFace.close_forest
#print axioms StanleyM3.HFT.WeightFace.close_core
#print axioms StanleyM3.HFT.WeightFace.root_from_lead
#print axioms StanleyM3.HFT.WeightFace.upper_degree

#print axioms StanleyM3.HFT.WeightFace.power_classes
#print axioms StanleyM3.HFT.WeightFace.count_bound
#print axioms StanleyM3.HFT.directions_at_infinity
#print axioms StanleyM3.HFT.Low.linear_child
#print axioms StanleyM3.HFT.Low.forest_count
#print axioms StanleyM3.HFT.Low.child_count
#print axioms StanleyM3.HFT.Low.common_count
#print axioms StanleyM3.HFT.Low.count_zero
#print axioms StanleyM3.HFT.Low.child_factor
#print axioms StanleyM3.HFT.Low.separated
#print axioms StanleyM3.HFT.Low.child_not_root
#print axioms StanleyM3.HFT.Low.root_exists

#print axioms StanleyM3.HFT.Low.absent_candidate
#print axioms StanleyM3.HFT.Low.absent_left
#print axioms StanleyM3.HFT.Low.some_present

#print axioms StanleyM3.HFT.Low.Separated.child
#print axioms StanleyM3.HFT.Low.separate
#print axioms StanleyM3.HFT.separateHFT
#print axioms StanleyM3.HFT.Low.specialize_root
#print axioms StanleyM3.HFT.Low.retract
#print axioms StanleyM3.HFT.Low.incl_fixed
#print axioms StanleyM3.HFT.Low.ci_inj
#print axioms StanleyM3.HFT.Low.coord_cut
#print axioms StanleyM3.HFT.Low.transfer_at

#print axioms StanleyM3.HFT.Low.low_sub
#print axioms StanleyM3.HFT.Low.low_delta
#print axioms StanleyM3.HFT.Low.diagonal_delta
#print axioms StanleyM3.HFT.Low.model_at
#print axioms StanleyM3.HFT.Low.Descends.poly
#print axioms StanleyM3.HFT.Low.Descends.dvd
#print axioms StanleyM3.HFT.Low.point_descends

#print axioms StanleyM3.HFT.Low.mapped_prod
#print axioms StanleyM3.HFT.Low.in_prod
#print axioms StanleyM3.HFT.Low.special_partner
#print axioms StanleyM3.HFT.Low.coprime_child
#print axioms StanleyM3.HFT.Low.trim
#print axioms StanleyM3.HFT.Low.models
#print axioms StanleyM3.HFT.Low.whole_transfer

#print axioms StanleyM3.HFT.Low.Separated.swap
#print axioms StanleyM3.HFT.Low.diagonal_impossible_left
#print axioms StanleyM3.HFT.irrdiff
#print axioms StanleyM3.HFT.Low.low_adjoin
#print axioms StanleyM3.HFT.Low.value_gap
#print axioms StanleyM3.HFT.Low.single_term
#print axioms StanleyM3.HFT.Low.degree_floor
#print axioms StanleyM3.HFT.Low.forced_irred

#print axioms StanleyM3.HFT.Low.middle_sum
#print axioms StanleyM3.HFT.Low.shared_large
#print axioms StanleyM3.HFT.Low.natural_partner

#print axioms StanleyM3.HFT.Low.whole_val
#print axioms StanleyM3.HFT.Low.whole_size
#print axioms StanleyM3.HFT.Low.child_val
#print axioms StanleyM3.HFT.Low.natural_forest
#print axioms StanleyM3.HFT.Low.whole_drop
#print axioms StanleyM3.HFT.Low.core_bounded
#print axioms StanleyM3.HFT.Low.gamma_root
#print axioms StanleyM3.HFT.Low.gamma_drop
#print axioms StanleyM3.HFT.Low.big_value

#print axioms StanleyM3.HFT.Low.core_large
#print axioms StanleyM3.HFT.Low.hasWhole_of_small
#print axioms StanleyM3.HFT.Low.whole_all
#print axioms StanleyM3.HFT.Low.has_constant

#print axioms StanleyM3.HFT.Low.rat_mem
#print axioms StanleyM3.HFT.Low.const_mem
#print axioms StanleyM3.HFT.Low.rat_low
#print axioms StanleyM3.HFT.Low.root_lift
#print axioms StanleyM3.HFT.Low.whole_dvd
#print axioms StanleyM3.HFT.Low.residual

#print axioms StanleyM3.HFT.Low.eval_top
#print axioms StanleyM3.HFT.Low.top_comparison
#print axioms StanleyM3.HFT.Low.strips
#print axioms StanleyM3.HFT.Low.compare_split

#print axioms StanleyM3.HFT.Low.group_low
#print axioms StanleyM3.HFT.Low.group_top
#print axioms StanleyM3.HFT.Low.strip_ne
#print axioms StanleyM3.HFT.Low.group_injective
#print axioms StanleyM3.HFT.Low.strip_impossible
#print axioms StanleyM3.HFT.Low.apply_strip
#print axioms StanleyM3.HFT.Low.product_nonzero
#print axioms StanleyM3.HFT.Low.no_whole

#print axioms StanleyM3.HFT.Low.scale_bound
#print axioms StanleyM3.HFT.Low.root_large
#print axioms StanleyM3.HFT.Low.only_max
#print axioms StanleyM3.HFT.scale
#print axioms StanleyM3.HFT.Low.exchange
#print axioms StanleyM3.HFT.Low.residue_scalar
#print axioms StanleyM3.HFT.Low.magnitude
#print axioms StanleyM3.HFT.Low.leading_scalar

#print axioms StanleyM3.HFT.Low.joint_alg
#print axioms StanleyM3.HFT.Low.choose_branch

#print axioms StanleyM3.HFT.Low.extend_place
#print axioms StanleyM3.HFT.Low.conjugate_cap

#print axioms StanleyM3.HFT.Low.rev_monic
#print axioms StanleyM3.HFT.Low.rev_eval
#print axioms StanleyM3.HFT.Low.rev_degree
#print axioms StanleyM3.HFT.Low.rev_cap
#print axioms StanleyM3.HFT.Low.polynomial_lift
#print axioms StanleyM3.HFT.Low.monic_reverse
#print axioms StanleyM3.HFT.Low.some_unbounded

#print axioms StanleyM3.HFT.Low.swap_coeff
#print axioms StanleyM3.HFT.Low.swap_degree
#print axioms StanleyM3.HFT.Low.swap_eval
#print axioms StanleyM3.HFT.Low.width_lift
#print axioms StanleyM3.HFT.Low.rev_dvd

#print axioms StanleyM3.HFT.Low.width_value
#print axioms StanleyM3.HFT.Low.leading_gap
#print axioms StanleyM3.HFT.Low.completion_width
#print axioms StanleyM3.HFT.Low.cross_width

#print axioms StanleyM3.HFT.Low.row_bound
#print axioms StanleyM3.HFT.Low.Frame.utr
#print axioms StanleyM3.HFT.Low.Frame.cap
#print axioms StanleyM3.HFT.Low.Frame.tr
#print axioms StanleyM3.HFT.Low.Frame.different
#print axioms StanleyM3.HFT.Low.Frame.degree
#print axioms StanleyM3.HFT.Low.Frame.poly

#print axioms StanleyM3.HFT.Low.Reverse.vanish
#print axioms StanleyM3.HFT.Low.Reverse.degree
#print axioms StanleyM3.HFT.Low.coeff_radius
#print axioms StanleyM3.HFT.Low.Reverse.box

#print axioms StanleyM3.HFT.Low.roof_coeff
#print axioms StanleyM3.HFT.Low.roof_bound
#print axioms StanleyM3.HFT.Low.roof_monic
#print axioms StanleyM3.HFT.Low.single_lead
#print axioms StanleyM3.HFT.Low.approx_pow
#print axioms StanleyM3.HFT.Low.approx_mul

#print axioms StanleyM3.HFT.Low.Box.approx
#print axioms StanleyM3.HFT.Low.Box.zero_top
#print axioms StanleyM3.HFT.Low.detect
#print axioms StanleyM3.HFT.Low.Reverse.leading

#print axioms StanleyM3.HFT.Low.eight_degree
#print axioms StanleyM3.HFT.Low.residue_ratio
#print axioms StanleyM3.HFT.Low.transfer_lead

#print axioms StanleyM3.HFT.Low.lift_near
#print axioms StanleyM3.HFT.Low.Reverse.lift

#print axioms StanleyM3.HFT.Low.Frame.oct
#print axioms StanleyM3.HFT.Low.Frame.lift_bounded
#print axioms StanleyM3.HFT.Low.Frame.quadratic

#print axioms StanleyM3.HFT.Low.linear_leftover
#print axioms StanleyM3.HFT.Low.zero_extra
#print axioms StanleyM3.HFT.Low.bounded_cubic

#print axioms StanleyM3.HFT.Low.correction
#print axioms StanleyM3.HFT.Low.cubic_line
#print axioms StanleyM3.HFT.Low.first_term

#print axioms StanleyM3.HFT.Low.correction_size
#print axioms StanleyM3.HFT.Low.rotation

#print axioms StanleyM3.HFT.Low.Frame.expansion
#print axioms StanleyM3.HFT.Low.Frame.no_bounded
#print axioms StanleyM3.HFT.Low.Frame.sharp
#print axioms StanleyM3.HFT.reverse
#print axioms StanleyM3.HFT.Low.sec_mul
#print axioms StanleyM3.HFT.Low.sec_pow
#print axioms StanleyM3.HFT.Low.sec_lead
#print axioms StanleyM3.HFT.Low.sec_value

#print axioms StanleyM3.HFT.Low.sec_sum
#print axioms StanleyM3.HFT.Low.slope_sum
#print axioms StanleyM3.HFT.Low.sec_approx
#print axioms StanleyM3.HFT.Low.simple_lead
#print axioms StanleyM3.HFT.Low.reverse_distance

#print axioms StanleyM3.HFT.Low.Steep.mul
#print axioms StanleyM3.HFT.Low.steep_poly
#print axioms StanleyM3.HFT.Low.steep_child
#print axioms StanleyM3.HFT.Low.steep_forest
#print axioms StanleyM3.HFT.Low.forward_distance

#print axioms StanleyM3.HFT.Low.filter_size
#print axioms StanleyM3.HFT.Low.two_children
#print axioms StanleyM3.HFT.Low.affine_width
#print axioms StanleyM3.HFT.Low.core_pair
#print axioms StanleyM3.HFT.Low.drop_six

#print axioms StanleyM3.HFT.Low.row_gap
#print axioms StanleyM3.HFT.Low.Frame.diff_bound

#print axioms StanleyM3.HFT.Low.highest
#print axioms StanleyM3.HFT.Low.exact_box
#print axioms StanleyM3.HFT.Low.val_sub
#print axioms StanleyM3.HFT.Low.val_C_mul
#print axioms StanleyM3.HFT.Low.val_X_mul
#print axioms StanleyM3.HFT.Low.cancel_top
#print axioms StanleyM3.HFT.Low.cancel_monic
#print axioms StanleyM3.HFT.Low.box_coeff
#print axioms StanleyM3.HFT.Low.eval_bound
#print axioms StanleyM3.HFT.Low.Box.sub
#print axioms StanleyM3.HFT.Low.pad

#print axioms StanleyM3.HFT.Low.eliminate_one
#print axioms StanleyM3.HFT.Low.eliminate_near

#print axioms StanleyM3.HFT.Low.gain
#print axioms StanleyM3.HFT.Low.near_parameter
#print axioms StanleyM3.HFT.Low.force_equal
#print axioms StanleyM3.HFT.Low.class_bound

#print axioms StanleyM3.HFT.Low.Frame.sized
#print axioms StanleyM3.HFT.Low.Frame.transfer
#print axioms StanleyM3.HFT.Low.Frame.realise

#print axioms StanleyM3.HFT.Low.Frame.impossible
#print axioms StanleyM3.HFT.resultant
#print axioms StanleyM3.HFT.dvd_indices
#print axioms StanleyM3.HFT.index_of_dvd
#print axioms StanleyM3.HFT.all_indices
#print axioms StanleyM3.HFT.cut_coeff_one
#print axioms StanleyM3.HFT.cut_U_one
#print axioms StanleyM3.HFT.pure_coeff_U

#print axioms StanleyM3.HFT.IntegralTree.injective
#print axioms StanleyM3.HFT.IntegralTree.Dz_eq
#print axioms StanleyM3.HFT.IntegralTree.realize
#print axioms StanleyM3.HFT.IntegralTree.embed_D
#print axioms StanleyM3.HFT.IntegralTree.embed_L
#print axioms StanleyM3.HFT.IntegralTree.embed_U
#print axioms StanleyM3.HFT.IntegralTree.Lz_degree
#print axioms StanleyM3.HFT.IntegralTree.Dz_monic
#print axioms StanleyM3.HFT.IntegralTree.Dz_degree
#print axioms StanleyM3.HFT.IntegralTree.embed_piece
#print axioms StanleyM3.HFT.IntegralTree.embed_P
#print axioms StanleyM3.HFT.IntegralTree.coeff_embed
#print axioms StanleyM3.HFT.IntegralTree.pure_Uz

#print axioms StanleyM3.HFT.proportional
#print axioms StanleyM3.HFT.primitive_U
#print axioms StanleyM3.HFT.primitive_sign
#print axioms StanleyM3.HFT.theorem_HFT

#print axioms StanleyM3.HFT.IntegralTree.imageD_monic
#print axioms StanleyM3.HFT.IntegralTree.imageD_degree
#print axioms StanleyM3.HFT.IntegralTree.imageD_eq
#print axioms StanleyM3.HFT.IntegralTree.imageL_eq
#print axioms StanleyM3.HFT.IntegralTree.Lz_zero
#print axioms StanleyM3.HFT.IntegralTree.imageU_eq
#print axioms StanleyM3.HFT.IntegralTree.image_lead
#print axioms StanleyM3.HFT.IntegralTree.imageU_linear
#print axioms StanleyM3.HFT.IntegralTree.imageD_irreducible
#print axioms StanleyM3.HFT.IntegralTree.imageD_injective
#print axioms StanleyM3.HFT.IntegralTree.separated_pieces

#print axioms StanleyM3.HFT.IntegralTree.pure_dvd
#print axioms StanleyM3.HFT.IntegralTree.weight_pos
#print axioms StanleyM3.HFT.IntegralTree.key_embed
#print axioms StanleyM3.HFT.IntegralTree.key_U
#print axioms StanleyM3.HFT.IntegralTree.factor_normal
#print axioms StanleyM3.HFT.IntegralTree.parity_factor

#print axioms StanleyM3.HFT.Profiles.inv_rec
#print axioms StanleyM3.HFT.Profiles.twice
#print axioms StanleyM3.HFT.Profiles.inv_natural
#print axioms StanleyM3.HFT.Profiles.inv_congr
#print axioms StanleyM3.HFT.Profiles.inv_cancel
#print axioms StanleyM3.HFT.Profiles.inv_pure

#print axioms StanleyM3.HFT.Profiles.embed_parts
#print axioms StanleyM3.HFT.Profiles.parts_zero
#print axioms StanleyM3.HFT.Profiles.entries_zero
#print axioms StanleyM3.HFT.Profiles.embed_entries
#print axioms StanleyM3.HFT.Profiles.series_unit
#print axioms StanleyM3.HFT.Profiles.entries_pure
#print axioms StanleyM3.HFT.Profiles.recover
#print axioms StanleyM3.HFT.Profiles.distinguish
#print axioms StanleyM3.HFT.Profiles.divisor
#print axioms StanleyM3.HFT.Profiles.odd_label

#print axioms StanleyM3.HFT.Profiles.parity_clash
#print axioms StanleyM3.HFT.Profiles.labels
#print axioms StanleyM3.HFT.Profiles.nonzero_minor

#print axioms StanleyM3.HFT.Profiles.cut_strict
#print axioms StanleyM3.HFT.Profiles.entries_low
#print axioms StanleyM3.HFT.Profiles.component
#print axioms StanleyM3.HFT.Profiles.minor_zero
#print axioms StanleyM3.HFT.Profiles.not_collinear
#print axioms StanleyM3.HFT.noncol
#print axioms StanleyM3.Cuts.mem_block
#print axioms StanleyM3.Cuts.block_mem
#print axioms StanleyM3.Cuts.mem_blocks
#print axioms StanleyM3.Cuts.eq_block
#print axioms StanleyM3.Cuts.mem_others
#print axioms StanleyM3.Cuts.size_blocks
#print axioms StanleyM3.Cuts.mon_pure
#print axioms StanleyM3.Cuts.complete_mon
#print axioms StanleyM3.Cuts.complete_sum

#print axioms StanleyM3.Cuts.active
#print axioms StanleyM3.Cuts.reachable_ind
#print axioms StanleyM3.Cuts.move_reach
#print axioms StanleyM3.Cuts.projectL
#print axioms StanleyM3.Cuts.projectR
#print axioms StanleyM3.Cuts.insideL
#print axioms StanleyM3.Cuts.insideR
#print axioms StanleyM3.Cuts.across

#print axioms StanleyM3.Cuts.side_mem
#print axioms StanleyM3.Cuts.left_block
#print axioms StanleyM3.Cuts.right_block
#print axioms StanleyM3.Cuts.right_omit
#print axioms StanleyM3.Cuts.other_union
#print axioms StanleyM3.Cuts.other_disjoint
#print axioms StanleyM3.Cuts.mon_join
#print axioms StanleyM3.Cuts.restore
#print axioms StanleyM3.Cuts.graft_sum
#print axioms StanleyM3.Cuts.leaf_sum

#print axioms StanleyM3.Cuts.exists_model
#print axioms StanleyM3.Cuts.Realizes.sizes
#print axioms StanleyM3.Cuts.Realizes.all_reach
#print axioms StanleyM3.Cuts.onto_edges
#print axioms StanleyM3.Cuts.Realizes.connected
#print axioms StanleyM3.Cuts.Realizes.edge_card
#print axioms StanleyM3.Cuts.Realizes.tree
#print axioms StanleyM3.Cuts.Realizes.bijective
#print axioms StanleyM3.Cuts.Realizes.recursion

#print axioms StanleyM3.Cuts.Realizes.edge_injective
#print axioms StanleyM3.Cuts.removed_subset
#print axioms StanleyM3.Cuts.delete_eq
#print axioms StanleyM3.Cuts.Realizes.index_removed
#print axioms StanleyM3.Cuts.Realizes.removed_injective
#print axioms StanleyM3.Cuts.Realizes.removed_onto
#print axioms StanleyM3.Cuts.Realizes.sum_subsets

#print axioms StanleyM3.Cuts.Realizes.cut_P
#print axioms StanleyM3.Cuts.Realizes.cut_U
#print axioms StanleyM3.Cuts.cut_sum
#print axioms StanleyM3.Cuts.cut_complete

#print axioms StanleyM3.Cuts.iso_block
#print axioms StanleyM3.Cuts.iso_other
#print axioms StanleyM3.Cuts.iso_mon
#print axioms StanleyM3.Cuts.edge_back
#print axioms StanleyM3.Cuts.edge_inverse
#print axioms StanleyM3.Cuts.moves_subset
#print axioms StanleyM3.Cuts.iso_P
#print axioms StanleyM3.Cuts.iso_U

#print axioms StanleyM3.Cuts.component_tree
#print axioms StanleyM3.Cuts.fork
#print axioms StanleyM3.Cuts.split_tree
#print axioms StanleyM3.Cuts.neighbor_or_single

#print axioms StanleyM3.Cuts.adj_index
#print axioms StanleyM3.Cuts.left_adj
#print axioms StanleyM3.Cuts.right_adj
#print axioms StanleyM3.Cuts.bridge_adj
#print axioms StanleyM3.Cuts.glue

#print axioms StanleyM3.Cuts.isolated
#print axioms StanleyM3.Cuts.from_graph
#print axioms StanleyM3.Cuts.Represents.agrees
#print axioms StanleyM3.Cuts.graph_cut_sum

#print axioms StanleyM3.HFT.Low.distinct_lifts
#print axioms StanleyM3.HFT.Low.matched_multiplicity

#print axioms StanleyM3.HFT.Low.pair_bound
#print axioms StanleyM3.HFT.Low.pair_submultiset
#print axioms StanleyM3.HFT.Low.split_estimate
#print axioms StanleyM3.HFT.Low.resultant_vanish

#print axioms StanleyM3.Cuts.Same.refl
#print axioms StanleyM3.Cuts.Same.trans
#print axioms StanleyM3.Cuts.Same.symm
#print axioms StanleyM3.Cuts.Same.attach
#print axioms StanleyM3.Cuts.switch_adj
#print axioms StanleyM3.Cuts.Same.swap
#print axioms StanleyM3.Cuts.Realizes.extract
#print axioms StanleyM3.Cuts.Realizes.unique
#print axioms StanleyM3.Cuts.Represents.iso
#print axioms StanleyM3.Cuts.cutP_eq_iff_iso

#print axioms StanleyM3.Cuts.graph_HFT

#print axioms StanleyM3.Cuts.cutVector_eq
#print axioms StanleyM3.Cuts.graph_noncol

