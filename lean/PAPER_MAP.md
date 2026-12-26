# Paper and Lean concordance · v3.0.0

The Main Theorem appears in `01_intro.tex` at line 54, with the Homogeneous Factor Theorem at line 70. The reconstruction proof ends in `07_disjoint.tex`. The 110 rows below include the induction definition and the proof of HFT. [PAPER_SHA256.txt](PAPER_SHA256.txt) records the corresponding section files, relative to `sections/`.

Names omit `StanleyM3.` A dot ● means that the proof or type of `main_theorem` reaches this declaration through project constants. Unmarked variants are verified separately. A row can use several results or a different argument. See the [source index](THEOREMS.md) and [dependency paths](DEPENDENCIES.md).

## Section 1. Finite trees

[Main.lean](StanleyM3/Main.lean) gives `main_theorem` for ordinary series, `reconstruct_of_X_eq` for finite palettes and `reconstruct_of_cutU_eq` for unsigned cuts. [VerifyInterface.lean](VerifyInterface.lean) exposes `InterfaceCheck.from_counts` and `InterfaceCheck.among_finite_trees`.

The reduction, contradiction and case split use [`M3.reduce_graphs`](StanleyM3/M3/Comparison.lean) ●, [`M3.Comparison.impossible`](StanleyM3/Main.lean) ●, [`M3.Comparison.branches`](StanleyM3/M3/Branches.lean) ●.

The graft example and its parameter bounds are independent of reconstruction. See [`Centroid.graft_parameters`](StanleyM3/Centroid/Examples.lean), [`Centroid.feasible_iff`](StanleyM3/Centroid/Examples.lean), [`Centroid.realize_minimum`](StanleyM3/Centroid/Examples.lean).

## Section 2. Global reductions and single-edge counts

`02_preliminaries.tex`. The ordinary series is compared on finite palettes before passing to cuts.

| Statement | Line | Lean declarations |
|---|---:|---|
| Cut data and rooted reconstruction<br>`lem:rooted` | 87 | [`NW.ordinaryX_eq_iff_cutU_eq`](StanleyM3/NW/Ordinary.lean)<br>[`Cuts.graph_cut_sum`](StanleyM3/Cuts/FromGraph.lean)<br>[`Cuts.cutP_eq_iff_iso`](StanleyM3/Cuts/RootIso.lean)<br>[`RTree.forest_injective`](StanleyM3/Polynomials.lean) ● |
| Centroid interval<br>`lem:window` | 109 | [`Centroid.window`](StanleyM3/Centroid/Window.lean) ●<br>[`M3.Pair.interval`](StanleyM3/M3/Window.lean) ●<br>[`M3.Pair.separate`](StanleyM3/M3/Terminal.lean) ● |
| Connected-set test<br>`lem:connected` | 171 | [`Connected.allSets_eq`](StanleyM3/Connected/AllSets.lean)<br>[`Connected.S_injective`](StanleyM3/Connected/Reconstruction.lean) ●<br>[`Connected.test`](StanleyM3/Connected/Test.lean) ●<br>[`Connected.degree_lt`](StanleyM3/Connected/Bounds.lean) ●<br>[`M3.Comparison.K_bound`](StanleyM3/M3/Comparison.lean) ●<br>[`Connected.K_ne`](StanleyM3/Connected/Reconstruction.lean) ●<br>[`Connected.degree_lt_prepared`](StanleyM3/Connected/Bounds.lean) ●<br>[`Connected.sum_P_ne`](StanleyM3/Connected/Test.lean) ● |
| Shifted powers<br>`lem:powers` | 207 | [`Moments.powers`](StanleyM3/Moments/Shifted.lean)<br>[`Moments.powers_short`](StanleyM3/Moments/Shifted.lean)<br>[`Moments.powers_nilpotent`](StanleyM3/Moments/Rows.lean)<br>[`Moments.powers_full`](StanleyM3/Moments/Shifted.lean) |
| Evaluation in a weight interval<br>`lem:inject` | 227 | [`Details.inject`](StanleyM3/Details/Window.lean)<br>[`Details.inject_graded`](StanleyM3/Details/Window.lean)<br>[`Details.inject_substitution`](StanleyM3/Details/Window.lean)<br>[`M3.Pair.eval_dvd`](StanleyM3/M3/InjectRoot.lean) ● |
| First weight and termination<br>`lem:terminal` | 259 | [`M3.Pair.row_sum`](StanleyM3/M3/Terminal.lean) ●<br>[`M3.Pair.column_sum`](StanleyM3/M3/Terminal.lean)<br>[`M3.Pair.terminal`](StanleyM3/M3/Terminal.lean) ● |
| Starting the descent<br>`lem:startH` | 312 | [`M3.Comparison.startH`](StanleyM3/M3/Start.lean) ●<br>[`M3.Pair.room`](StanleyM3/M3/Start.lean) ● |
| Completion recurrence<br>`lem:rec` | 338 | [`M3.Pair.rec0`](StanleyM3/M3/Recurrence.lean)<br>[`M3.Prepared.rec1`](StanleyM3/M3/Recurrence.lean) ●<br>[`M3.Prepared.shift`](StanleyM3/M3/Shift.lean) ● |
| A direct branch at a prepared level<br>`lem:direct` | 368 | [`Connected.direct`](StanleyM3/Connected/Direct.lean) ●<br>[`M3.Comparison.lt_of_common`](StanleyM3/M3/Comparison.lean) ● |
| Passing a level without a direct branch<br>`lem:pass` | 486 | [`M3.Prepared.pass`](StanleyM3/M3/Pass.lean) ●<br>[`M3.Prepared.regular`](StanleyM3/M3/Regular.lean) ●<br>[`M3.Prepared.advance_regular`](StanleyM3/M3/Pass.lean) ● |
| Global reduction<br>`prop:global` | 563 | [`M3.Comparison.master`](StanleyM3/M3/Global.lean)<br>[`M3.Comparison.active`](StanleyM3/M3/Global.lean) ●<br>[`M3.Comparison.small_lt`](StanleyM3/M3/Global.lean) ●<br>[`M3.Comparison.three_of_ne`](StanleyM3/M3/Global.lean) |
| Quadratic weights<br>`lem:polygon` | 603 | [`Moments.polygon`](StanleyM3/Moments/Polygon.lean)<br>[`Moments.Quadratic.generic`](StanleyM3/Moments/Polygon.lean)<br>[`Moments.Quadratic.coordinates`](StanleyM3/Moments/PolygonGeometry.lean) |
| Divided differences<br>`lem:ratios` | 636 | [`Moments.ratios`](StanleyM3/Moments/Ratios.lean) ●<br>[`Moments.ratios_pure`](StanleyM3/Moments/Main.lean) |
| The larger varying index<br>`lem:highcol` | 678 | [`HighCol.highcol`](StanleyM3/HighCol/Main.lean) ●<br>[`HighCol.highcol_impossible`](StanleyM3/HighCol/Main.lean) ● |
| Matching single-edge counts<br>`lem:countpair` | 841 | [`HighCol.countpair`](StanleyM3/HighCol/CountPair.lean) ●<br>[`HighCol.paired_endpoints`](StanleyM3/HighCol/CountPair.lean) ● |
| The last column matches<br>`lem:lastcol` | 931 | [`Obstruction.Candidates.lastcol`](StanleyM3/Obstruction/LastColumn.lean) ●<br>[`Obstruction.Candidates.gamma_zero`](StanleyM3/Obstruction/LastColumn.lean) ● |
| The forced quadratic term<br>`lem:forced` | 1015 | [`Obstruction.Aligned.forced`](StanleyM3/Obstruction/Forced.lean) ●<br>[`Obstruction.Forced.gather_value`](StanleyM3/Obstruction/ForcedData.lean) ●<br>[`Obstruction.Forced.gather_deriv`](StanleyM3/Obstruction/ForcedData.lean) ● |
| Separation of the two degrees<br>`lem:twodeg` | 1082 | [`Details.twodeg`](StanleyM3/Details/TwoDeg.lean)<br>[`Details.forced_next`](StanleyM3/Details/TwoDeg.lean)<br>[`Obstruction.twodeg`](StanleyM3/Obstruction/TwoDegrees.lean) ● |
| Truncation obstruction<br>`lem:truncate` | 1130 | [`Obstruction.truncate`](StanleyM3/Obstruction/Truncate.lean) ●<br>[`Obstruction.Forced.impossible`](StanleyM3/Obstruction/ForcedData.lean) ● |
| Common single-edge table<br>`thm:onecut` | 1210 | [`Obstruction.onecut`](StanleyM3/Obstruction/OneCut.lean) ● |
| Common positions<br>`cor:positions` | 1223 | [`Path.positions`](StanleyM3/Path/Positions.lean) ●<br>[`Path.nested_positions`](StanleyM3/Path/Positions.lean) ●<br>[`Path.consecutive_child`](StanleyM3/Path/Positions.lean) ●<br>[`Path.Table.linear`](StanleyM3/Path/Main.lean) |

## Section 3. Homogeneous factors and noncollinearity

`03_homogeneous_factors.tex`. The valuation and elimination argument replaces the analysis at infinity. See [HFT notes](HFT_NOTES.md).

| Statement | Line | Lean declarations |
|---|---:|---|
| Reduction to two multisets<br>`lem:bags` | 25 | [`HFT.bags`](StanleyM3/HFT/Reduction.lean) ● |
| Small indices<br>`lem:small` | 55 | [`HFT.small`](StanleyM3/HFT/SmallIndices.lean) ●<br>[`HFT.D_dvd_B`](StanleyM3/HFT/Divisibility.lean) ●<br>[`HFT.column_lead`](StanleyM3/HFT/Columns.lean)<br>[`HFT.gauss_dvd`](StanleyM3/HFT/Gauss.lean) ●<br>[`HFT.Row.exclude`](StanleyM3/HFT/Integral.lean) ●<br>[`HFT.Cert.bezout1`](StanleyM3/HFT/Bezout.lean) ●<br>[`HFT.Cert.bezout8`](StanleyM3/HFT/Bezout.lean) ● |
| Unused indices<br>`lem:unused` | 132 | [`HFT.unused`](StanleyM3/HFT/Unused.lean)<br>[`HFT.Unused.from_bags`](StanleyM3/HFT/Unused.lean) ●<br>[`HFT.Unused.common`](StanleyM3/HFT/Descent.lean) ●<br>[`HFT.Unused.alg_max`](StanleyM3/HFT/Descent.lean) ● |
| A missing child forces affinity<br>`lem:missingHFT` | 196 | [`HFT.missingHFT`](StanleyM3/HFT/Missing.lean)<br>[`HFT.High.missing`](StanleyM3/HFT/Missing.lean) ● |
| No affine relation<br>`lem:noaffine` | 235 | [`HFT.noaffine`](StanleyM3/HFT/NoAffine.lean) ● |
| Polynomial parameters<br>`lem:parameters` | 282 | [`HFT.parameters`](StanleyM3/HFT/Parameters.lean) ●<br>[`HFT.bag_parameters`](StanleyM3/HFT/SmallPartners.lean) |
| The two directions<br>`lem:reflection` | 349 | [`HFT.reflection`](StanleyM3/HFT/Reflection.lean) ● |
| Elimination of the quadratic<br>`lem:noquad` | 380 | [`HFT.noquad`](StanleyM3/HFT/NoQuad.lean) ● |
| The two kinds of maximal roots<br>`lem:balanced` | 488 | [`HFT.balanced`](StanleyM3/HFT/Balanced.lean) ● |
| Presence and separation of maximal children<br>`lem:separateHFT` | 568 | [`HFT.separateHFT`](StanleyM3/HFT/Separate.lean) ● |
| An irreducible difference<br>`lem:irrdiff` | 601 | [`HFT.irrdiff`](StanleyM3/HFT/IrrDiff.lean) ● |
| Exclusion of the natural scale<br>`lem:scale` | 638 | [`HFT.scale`](StanleyM3/HFT/Scale.lean) ●<br>[`HFT.Low.choose_branch`](StanleyM3/HFT/BranchChoice.lean) ● |
| Affine orbits<br>`lem:orbits` | 725 | [`HFT.orbits`](StanleyM3/HFT/PureExtension.lean)<br>[`HFT.Affine.orbits`](StanleyM3/HFT/AffineOrbits.lean) ●<br>[`HFT.Affine.mod8_injective`](StanleyM3/HFT/ModEight.lean)<br>[`HFT.Galois.degree_orbit`](StanleyM3/HFT/GaloisOrbits.lean) ● |
| Possible directions<br>`lem:directions` | 773 | [`HFT.directions`](StanleyM3/HFT/DirectionBounds.lean) ●<br>[`HFT.directions_at_infinity`](StanleyM3/HFT/DirectionsAtInfinity.lean) ●<br>[`HFT.direction_classes`](StanleyM3/HFT/DirectionClasses.lean) |
| Reverse roots<br>`lem:reverse` | 846 | [`HFT.reverse`](StanleyM3/HFT/Reverse.lean)<br>[`HFT.Low.Frame.poly`](StanleyM3/HFT/ReverseBound.lean) ●<br>[`HFT.Low.Frame.sharp`](StanleyM3/HFT/Reverse.lean) ●<br>[`HFT.Low.rev_dvd`](StanleyM3/HFT/BivariateLift.lean) ● |
| Two conjugacy classes<br>`lem:resultant` | 890 | [`HFT.resultant`](StanleyM3/HFT/TwoClasses.lean) ●<br>[`HFT.resultant_exponent_neg`](StanleyM3/HFT/DirectionBounds.lean) ●<br>[`HFT.Low.force_equal`](StanleyM3/HFT/ForceEquality.lean) ●<br>[`HFT.Low.class_bound`](StanleyM3/HFT/ForceEquality.lean) ●<br>[`HFT.Low.resultant_vanish`](StanleyM3/HFT/ResultantProduct.lean) |
| Proof of Theorem HFT<br>`Theorem HFT` | 955 | [`HFT.theorem_HFT`](StanleyM3/HFT/Main.lean) ●<br>[`HFT.primitive_sign`](StanleyM3/HFT/Main.lean) ●<br>[`Cuts.graph_HFT`](StanleyM3/Cuts/GraphHFT.lean) |
| Weight profiles and inverse profiles<br>`cor:noncol` | 967 | [`HFT.noncol`](StanleyM3/HFT/ProfileField.lean) ●<br>[`Cuts.graph_noncol`](StanleyM3/Cuts/GraphProfiles.lean) |

## Section 4. First failure and pairing

`04_first_divergence.tex`. The common path product is taken over branches off the path. The repeated-label test is separate from existence of a match.

| Statement | Line | Lean declarations |
|---|---:|---|
| Induction assertion<br>`def:induction` | 11 | [`Path.assertion_iff`](StanleyM3/Path/Induction.lean)<br>[`Path.assertion_zero`](StanleyM3/Path/Induction.lean) ●<br>[`Path.first_failure`](StanleyM3/Path/Induction.lean) ● |
| Path truncation and return<br>`lem:path` | 33 | [`Path.path`](StanleyM3/Path/Main.lean) ●<br>[`Path.SameThrough.route_eq`](StanleyM3/Path/Recovery.lean) ● |
| Convolution of marked coefficients<br>`lem:convolution` | 75 | [`Path.markpath`](StanleyM3/Path/Division.lean) ●<br>[`Path.firstmark`](StanleyM3/Path/Division.lean) ●<br>[`Path.common_kernel`](StanleyM3/Path/Induction.lean) |
| A first-layer comparison<br>`lem:firstlayer` | 131 | [`Pairing.firstlayer`](StanleyM3/Pairing/FirstLayer.lean) |
| A forced earlier position<br>`lem:earlier` | 179 | [`Pairing.earlier`](StanleyM3/Pairing/EarlierMark.lean) |
| Interpolation of a short list of points<br>`lem:plane` | 222 | [`Pairing.plane`](StanleyM3/Pairing/Plane.lean) |
| Pairing at a present position<br>`prop:pairpresent` | 248 | [`Pairing.pairpresent`](StanleyM3/Pairing/Present.lean) ● |
| The orthogonal column<br>`lem:orth` | 366 | [`Pairing.Unmatched.orthsum`](StanleyM3/Pairing/OrthSum.lean) ●<br>[`Pairing.orth`](StanleyM3/Pairing/Orth.lean) ●<br>[`Pairing.orth_series`](StanleyM3/Pairing/SeriesOrth.lean) |
| Pairing at a missing position<br>`prop:pairmissing` | 412 | [`Pairing.pairmissing`](StanleyM3/Pairing/PairMissing.lean) ● |
| Repeated matched labels<br>`lem:repeated` | 520 | [`M3.Pair.repeated`](StanleyM3/M3/Repeated.lean) ● |
| First-divergence pairing<br>`thm:pair` | 571 | [`Pairing.pair`](StanleyM3/Pairing/Pair.lean) ● |

## Section 5. Shared upper remainders

`05_shared_upper.tex`. The main proof uses primitivity and noncollinearity. The FiveDetails results give stronger local conclusions independently.

| Statement | Line | Lean declarations |
|---|---:|---|
| Primitivity in every prime characteristic<br>`lem:primitive` | 17 | [`Shared.Data.primitive`](StanleyM3/Shared/Normalize.lean) ●<br>[`Shared.Data.distinct_prime`](StanleyM3/Shared/Normalize.lean) ● |
| A parity factor<br>`lem:parity` | 103 | [`Shared.Data.parity_factor`](StanleyM3/Shared/CommonFactor.lean)<br>[`Shared.EvenPrime.distinguishes`](StanleyM3/Shared/Parity.lean) ●<br>[`Shared.Collision.common_factor`](StanleyM3/Shared/CommonFactor.lean) |
| Two changes of marks<br>`lem:twowindows` | 150 | [`Shared.Data.twowindows`](StanleyM3/Shared/TwoWindows.lean)<br>[`Shared.Data.clear_beta`](StanleyM3/Shared/TwoWindows.lean)<br>[`Shared.Window.low`](StanleyM3/Shared/Transfer.lean) ●<br>[`Shared.grid_high`](StanleyM3/Shared/Upper.lean) ● |
| One pair and a forbidden endpoint<br>`prop:onepair` | 176 | [`Shared.Data.onepair_for`](StanleyM3/Shared/UniquePair.lean)<br>[`Shared.Collision.unique_pair`](StanleyM3/Shared/UniquePair.lean)<br>[`Shared.Data.onepair`](StanleyM3/Shared/CommonFactor.lean) ● |
| Three moment comparisons<br>`lem:gamom` | 278 | [`Gamma.Frame.gamom`](StanleyM3/Gamma/ThreeMoments.lean) |
| Derivative at the genuine roots<br>`lem:gamder` | 327 | [`FiveDetails.gamder`](StanleyM3/FiveDetails/Main.lean)<br>[`FiveDetails.Variation.gamder`](StanleyM3/FiveDetails/GammaDerivative.lean) |
| Room for the extension<br>`prop:room` | 404 | [`FiveDetails.room_variation`](StanleyM3/FiveDetails/Main.lean)<br>[`FiveDetails.room`](StanleyM3/FiveDetails/Room.lean) |
| Affinity on the next interval<br>`lem:extend` | 508 | [`FiveDetails.extend`](StanleyM3/FiveDetails/Main.lean)<br>[`FiveDetails.extend_series`](StanleyM3/FiveDetails/Main.lean)<br>[`Gamma.Gate.extend`](StanleyM3/Gamma/Extend.lean) ● |
| Exclusion of case $\gamma$<br>`thm:gamma` | 558 | [`Gamma.gamma`](StanleyM3/Gamma/Main.lean) ●<br>[`Gamma.Frame.impossible`](StanleyM3/Gamma/Main.lean) ● |

## Section 6. Cross-side matching

`06_cross_side.tex`. For a delayed mismatch, Many.late takes projected power sums after rational specialization of the original variables. Both immediate and delayed mismatches enter the contradiction.

| Statement | Line | Lean declarations |
|---|---:|---|
| No repeated matched type<br>`prop:betarepeat` | 14 | [`Cross.Mixed.matching`](StanleyM3/Cross/Match.lean) ●<br>[`Cross.Mixed.align`](StanleyM3/Cross/Alignment.lean) ●<br>[`Cross.Mixed.dichotomy`](StanleyM3/Cross/Alignment.lean) ● |
| The first completion<br>`lem:betawindow` | 83 | [`Cross.same_window`](StanleyM3/Cross/Window.lean) ●<br>[`Cross.different_window`](StanleyM3/Cross/Window.lean) ●<br>[`Cross.same_diagonal`](StanleyM3/Cross/Window.lean) ●<br>[`Cross.row_sum`](StanleyM3/Cross/RowOrder.lean) ●<br>[`Cross.lead_ne`](StanleyM3/Cross/RowOrder.lean) ● |
| Scaled mixed moments<br>`lem:betamom` | 154 | [`Cross.moments`](StanleyM3/Cross/Moment.lean) ●<br>[`Cross.betamom`](StanleyM3/Cross/CombineMoments.lean) |
| Distinct leading entries<br>`lem:betaleading` | 185 | [`Cross.Alternate.betaleading`](StanleyM3/Cross/BetaLeading.lean)<br>[`Cross.Alternate.node_ratio`](StanleyM3/Cross/AffineNodes.lean) ●<br>[`Cross.Frames.double_height`](StanleyM3/Cross/Noncol.lean) ● |
| No early change below the matched cut<br>`lem:betaearly` | 229 | [`Cross.Alternate.early`](StanleyM3/Cross/Early.lean) ● |
| Exclusion of case $\beta_2$<br>`prop:beta2` | 313 | [`Cross.Alternate.impossible`](StanleyM3/Cross/InverseCut.lean) ●<br>[`Cross.Opening.same`](StanleyM3/Cross/InverseCut.lean) ● |
| Integral interpolation<br>`lem:integral` | 376 | [`Interpolation.integral`](StanleyM3/Interpolation/Integral.lean)<br>[`Interpolation.action_row`](StanleyM3/Interpolation/Remainder.lean)<br>[`Interpolation.degree_from_action`](StanleyM3/Interpolation/Triangular.lean) |
| A second marked direction<br>`lem:direction` | 424 | [`Direction.direction`](StanleyM3/Direction/Main.lean)<br>[`Direction.paired`](StanleyM3/Direction/Main.lean)<br>[`Interpolation.accelerate`](StanleyM3/Interpolation/Direction.lean) |
| Exact determinants before the first change<br>`lem:det` | 473 | [`Cross.Opening.det`](StanleyM3/Cross/Determinant.lean)<br>[`Cross.PairedMark.exact_minor`](StanleyM3/Cross/Room.lean) ● |
| A next varying segment is necessary<br>`lem:nextpaired` | 518 | [`Cross.Record.next_change`](StanleyM3/Cross/Variation.lean) ●<br>[`Cross.Reach.beyond`](StanleyM3/Cross/Under.lean) ●<br>[`Cross.Reach.lower_half`](StanleyM3/Cross/Under.lean) ● |
| The boundary $j=q$<br>`lem:jq` | 610 | [`Cross.Trial.diag_less`](StanleyM3/Cross/Trial.lean) ●<br>[`Cross.Trial.next_half`](StanleyM3/Cross/Trial.lean) ●<br>[`Cross.Step.strict`](StanleyM3/Cross/Strict.lean) ●<br>[`Cross.Edge.impossible`](StanleyM3/Cross/PolarEdge.lean) ● |
| Existence of a first within-pair mismatch<br>`cor:firstwrong` | 695 | [`Cross.Opening.firstwrong`](StanleyM3/Cross/FirstWrong.lean) ●<br>[`Cross.History.firstwrong`](StanleyM3/Cross/FirstWrong.lean) ● |
| Two identities at the first mismatch<br>`lem:twosums` | 716 | [`SixDetails.twosums`](StanleyM3/SixDetails/TwoSums.lean)<br>[`SixDetails.derivative_forest`](StanleyM3/SixDetails/RawSlope.lean) |
| The first new variation for three branches<br>`prop:threefirst` | 777 | [`Cross.Probe.excludes_initial`](StanleyM3/Cross/FirstThree.lean) ●<br>[`Cross.Mismatch.delayed`](StanleyM3/Cross/FirstThree.lean) |
| A single functional for all records<br>`lem:phi` | 969 | [`Cross.Mismatch.phi`](StanleyM3/Cross/OneFunctional.lean)<br>[`Cross.Probe.mean_at_zero`](StanleyM3/Cross/OneFunctional.lean)<br>[`Cross.Probe.jump_Q`](StanleyM3/Cross/OneFunctional.lean) |
| One backward step<br>`lem:backward` | 1038 | [`SixDetails.backward`](StanleyM3/SixDetails/Backward.lean)<br>[`Cross.Reversal.indicators`](StanleyM3/Cross/BackSlice.lean) ● |
| Exclusion of three paired branches<br>`prop:threeback` | 1153 | [`Cross.threeback`](StanleyM3/Cross/ThreeBack.lean) ●<br>[`Cross.Probe.no_history`](StanleyM3/Cross/ThreeBack.lean) ● |
| A quadratic from the third moment<br>`lem:quadinterp` | 1242 | [`Interpolation.quadinterp`](StanleyM3/Interpolation/Quadratic.lean)<br>[`Interpolation.Residues.triangular`](StanleyM3/Interpolation/Residues.lean)<br>[`Interpolation.multiple_contradiction`](StanleyM3/Interpolation/Multiple.lean) |
| Lifting the quadratic and finding opposite signs<br>`lem:coniclift` | 1286 | [`Interpolation.coniclift`](StanleyM3/Interpolation/ConicLift.lean)<br>[`Interpolation.opposite_from_cubic`](StanleyM3/Interpolation/Quadratic.lean)<br>[`Conic.opposite_at`](StanleyM3/Conic/Main.lean) |
| Reattaching opposite differences<br>`lem:opprejoin` | 1383 | [`Interpolation.opprejoin`](StanleyM3/Interpolation/Reattach.lean)<br>[`Many.Sheet.rejoin`](StanleyM3/Many/Return.lean) ● |
| The delayed mismatch<br>`prop:late` | 1401 | [`Many.late`](StanleyM3/Many/Late.lean) ●<br>[`Many.Grid.opposite`](StanleyM3/Many/Lift.lean) ● |
| Separation of the derivative<br>`lem:net` | 1559 | [`SixDetails.net`](StanleyM3/SixDetails/Net.lean)<br>[`Many.Scene.network`](StanleyM3/Many/RowOrder.lean) ● |
| Scaled root comparison<br>`lem:scaled` | 1631 | [`Scaled.scaled`](StanleyM3/Scaled/Comparison.lean)<br>[`Scaled.network_scaled`](StanleyM3/Scaled/Main.lean)<br>[`Scaled.automatic`](StanleyM3/Scaled/Main.lean) |
| Rigidity at the initial cut<br>`lem:rigid` | 1679 | [`GeoRows.rigid`](StanleyM3/GeoRows/Rigid.lean) ●<br>[`Track.affine`](StanleyM3/Track/Main.lean) ● |
| The immediate mismatch<br>`prop:immediate` | 1823 | [`Many.Network.impossible`](StanleyM3/Many/Main.lean) ●<br>[`Track.opposite`](StanleyM3/Track/Rescale.lean) ●<br>[`Many.Network.reflect_pair`](StanleyM3/Many/Quotients.lean) ●<br>[`Many.impossible`](StanleyM3/Many/Main.lean) ● |
| Exclusion of case $\beta$<br>`thm:beta` | 1936 | [`Cross.Mixed.impossible`](StanleyM3/Main.lean) ●<br>[`Cross.beta_mixed`](StanleyM3/Cross/Beta.lean) ●<br>[`Cross.threeback`](StanleyM3/Cross/ThreeBack.lean) ●<br>[`Many.impossible`](StanleyM3/Many/Main.lean) ● |

## Section 7. Disjoint upper remainders

`07_disjoint.tex`. The main descent uses the longer interval for all multiplicities at least four. Four.four independently proves the four-branch bound on the shorter interval. Triangle.twohigh verifies the ordinary quadratic coefficients, including zero and negative residual budgets.

| Statement | Line | Lean declarations |
|---|---:|---|
| Translation and moments<br>`lem:alphamom` | 42 | [`GeneralMarks.alphamom`](StanleyM3/GeneralMarks/Translation.lean)<br>[`GeneralMarks.raw_of_pair`](StanleyM3/GeneralMarks/Main.lean)<br>[`GeneralMarks.geo_of_pair`](StanleyM3/GeneralMarks/Main.lean)<br>[`Disjoint.alphamom`](StanleyM3/Disjoint/Increments.lean) ● |
| An interval from an earlier completion<br>`lem:alpharoom` | 92 | [`Disjoint.alpharoom`](StanleyM3/Disjoint/Room.lean) ●<br>[`Disjoint.Row.long`](StanleyM3/Disjoint/Room.lean) ●<br>[`Disjoint.Record.row`](StanleyM3/Disjoint/OldMarks.lean) ● |
| Geometric expansion<br>`lem:alphaexp` | 174 | [`Disjoint.Record.corrected_transfer`](StanleyM3/Disjoint/Inside.lean) ●<br>[`Disjoint.Record.Next.corrected_difference`](StanleyM3/Disjoint/Inside.lean) ●<br>[`Disjoint.Record.slope_initial`](StanleyM3/Disjoint/Slopes.lean) ●<br>[`Disjoint.Record.Next.slope_later`](StanleyM3/Disjoint/Older.lean) ● |
| Two marks and the highest available vertex<br>`lem:twohigh` | 226 | [`Disjoint.double_host`](StanleyM3/Disjoint/HighPair.lean) ●<br>[`Disjoint.twohigh_order`](StanleyM3/Disjoint/HighPair.lean) ●<br>[`Disjoint.twohigh_eq`](StanleyM3/Disjoint/HighPair.lean) ●<br>[`Disjoint.twohigh_quiet`](StanleyM3/Disjoint/HighPair.lean)<br>[`Triangle.triD_coeff`](StanleyM3/Triangle/System.lean)<br>[`Triangle.isolate_repeated`](StanleyM3/Triangle/System.lean)<br>[`Triangle.double_high`](StanleyM3/Triangle/TwoHigh.lean)<br>[`Triangle.double_budget`](StanleyM3/Triangle/TwoHigh.lean)<br>[`Triangle.twohigh`](StanleyM3/Triangle/TwoHigh.lean) |
| Another variation in the geometric range<br>`lem:geomnext` | 308 | [`Disjoint.geomnext`](StanleyM3/Disjoint/GeoNext.lean) ● |
| Multiplicity at a new cut<br>`lem:alphamatch` | 394 | [`Disjoint.Record.Next.alphamatch`](StanleyM3/Disjoint/Change.lean) ●<br>[`Disjoint.Record.Next.alphaorder`](StanleyM3/Disjoint/AlphaOrder.lean) ● |
| Recovering a path factor at the initial record<br>`lem:affpath` | 451 | [`Disjoint.Record.Next.affpath`](StanleyM3/Disjoint/AffPath.lean) ● |
| Separation of one pair<br>`lem:isolate` | 495 | [`Disjoint.Criterion.isolate`](StanleyM3/Disjoint/Isolate.lean) ● |
| A direction list<br>`lem:hull` | 535 | [`Polygon.hull`](StanleyM3/Polygon/Hull.lean)<br>[`Polygon.Shape.Affine.equivalence`](StanleyM3/Polygon/Chart.lean)<br>[`Polygon.Shape.Affine.regular`](StanleyM3/Polygon/Regular.lean) |
| Lifting the directions<br>`lem:directionslift` | 586 | [`Polygon.directionslift_exact`](StanleyM3/Polygon/Plane.lean)<br>[`Polygon.duo_marks`](StanleyM3/Polygon/Marks.lean)<br>[`Polygon.duo`](StanleyM3/Polygon/Duo.lean) |
| Preservation of disjointness with linear marks<br>`prop:alphalinear` | 730 | [`Disjoint.alphalinear`](StanleyM3/Disjoint/FourOrMore.lean) ● |
| At least five branches<br>`cor:five` | 801 | [`Disjoint.four_or_more`](StanleyM3/Disjoint/FourOrMore.lean) ● |
| The four-branch quadratic calculation<br>`prop:four` | 813 | [`Four.four`](StanleyM3/Four/Main.lean)<br>[`Four.room_four_step`](StanleyM3/Four/Main.lean) |
| Four branches<br>`cor:four` | 940 | [`Disjoint.four_or_more`](StanleyM3/Disjoint/FourOrMore.lean) ● |
| Original weights at the initial disjoint record<br>`lem:rawfirst` | 976 | [`Three.rawfirst`](StanleyM3/Three/RawDisjoint.lean) |
| Original weights at a later disjoint record<br>`lem:rawlater` | 1081 | [`Three.rawlater`](StanleyM3/Three/RawDisjoint.lean) |
| Original weights with a genuine matching<br>`lem:rawmatched` | 1153 | [`Three.rawmatched`](StanleyM3/Three/RawMatched.lean) |
| Removing terms with two marks in a branch<br>`lem:dequad` | 1251 | [`Three.TripleFrame.dequad`](StanleyM3/Three/Dequad.lean) ● |
| Three-row reflection<br>`lem:rowreflection` | 1328 | [`Details.rowreflection`](StanleyM3/Details/Reflect.lean) |
| Room at the critical first step<br>`lem:critroom` | 1363 | [`Three.TripleFrame.critroom`](StanleyM3/Three/Negative.lean) ● |
| The first new segment is disjoint<br>`prop:firstthree` | 1509 | [`Three.firstthree`](StanleyM3/Three/NextMark.lean) ● |
| A disjoint next segment<br>`lem:threecross` | 1626 | [`Three.Frame.threecross`](StanleyM3/Three/Boundary.lean) ● |
| A shared next segment at a later step<br>`lem:threecrossmatch` | 1718 | [`Three.Frame.threecrossmatch`](StanleyM3/Three/Boundary.lean) ● |
| A bound using all earlier marks<br>`lem:allcomplete` | 1786 | [`Three.allcomplete`](StanleyM3/Three/AllComplete.lean) ● |
| Three branches<br>`cor:three` | 1860 | [`Three.three`](StanleyM3/Three/Main.lean) ● |
