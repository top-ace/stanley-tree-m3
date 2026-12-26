# Reading the proof term of `StanleyM3.main_theorem`

These paths come from [AuditEnvironment.lean](AuditEnvironment.lean). For each project constant the audit inspects its type and body, including private and generated names. It follows references by breadth-first search. Paths below show only indexed declarations. Intermediate definitions may be suppressed. All names omit `StanleyM3.`

The [main proof](StanleyM3/Main.lean) passes from ordinary series to finite palettes, cut data and centroid branches. At a first failure with 0 < k and mk < a, `M3.Comparison.branches` eliminates the shared case. The remaining lists either have a common type across sides or are disjoint.

## Counting conventions

Each row counts the entry itself. Rows overlap. A module import alone contributes no proof dependency.

| Entry | Reachable project names | Indexed names |
|---|---:|---:|
| [`main_theorem`](StanleyM3/Main.lean) | 15,348 | 6,930 |
| [`NW.ordinaryX_eq_iff_cutU_eq`](StanleyM3/NW/Ordinary.lean) | 75 | 42 |
| [`M3.reduce_graphs`](StanleyM3/M3/Comparison.lean) | 362 | 194 |
| [`M3.Comparison.master`](StanleyM3/M3/Global.lean) | 1,223 | 667 |
| [`M3.Comparison.branches`](StanleyM3/M3/Branches.lean) | 8,246 | 3,796 |
| [`Gamma.gamma`](StanleyM3/Gamma/Main.lean) | 8,207 | 3,788 |
| [`Cross.Mixed.impossible`](StanleyM3/Main.lean) | 7,434 | 3,373 |
| [`Disjoint.Alpha.impossible`](StanleyM3/Main.lean) | 7,239 | 3,251 |
| [`HFT.theorem_HFT`](StanleyM3/HFT/Main.lean) | 2,110 | 873 |
| [`HFT.noncol`](StanleyM3/HFT/ProfileField.lean) | 2,192 | 919 |
| [`FiveDetails.gamder`](StanleyM3/FiveDetails/Main.lean) | 4,188 | 1,906 |
| [`FiveDetails.room`](StanleyM3/FiveDetails/Room.lean) | 4,694 | 2,124 |
| [`FiveDetails.extend`](StanleyM3/FiveDetails/Main.lean) | 4,737 | 2,138 |
| [`Four.four`](StanleyM3/Four/Main.lean) | 1,709 | 812 |
| [`Triangle.twohigh`](StanleyM3/Triangle/TwoHigh.lean) | 780 | 348 |
| [`Centroid.feasible_iff`](StanleyM3/Centroid/Examples.lean) | 291 | 154 |

## Graphs and the counterexample reduction

- `main_theorem` → `NW.ordinaryX_eq_iff_X_eq`
- `main_theorem` → `reconstruct_of_X_eq` → `M3.reduce_graphs` → `NW.X_eq_iff_cutU_eq`
- `main_theorem` → `reconstruct_of_X_eq` → `M3.reduce_graphs` → `Centroid.window`
- `main_theorem` → `reconstruct_of_X_eq` → `M3.reduce_graphs` → `Centroid.window` → `Centroid.comparison` → `Centroid.parameters_eq`
- `main_theorem` → `reconstruct_of_X_eq` → `M3.reduce_graphs` → `Cuts.Represents.iso`
- `main_theorem` → `reconstruct_of_X_eq` → `M3.Comparison.impossible`
- `main_theorem` → `reconstruct_of_X_eq` → `M3.Comparison.impossible` → `M3.Comparison.branches`

## Weight interval and first difference

- `M3.Comparison.impossible` → `Cross.Mixed.impossible` → `Cross.beta_mixed` → `Cross.opening` → `Cross.Mixed.account` → `M3.Comparison.book` → `M3.Comparison.small_lt`
- `M3.Comparison.impossible` → `Cross.Mixed.impossible` → `Cross.beta_mixed` → `Cross.opening` → `Cross.Mixed.account` → `Cross.Mixed.below` → `M3.Comparison.active`
- `M3.Comparison.impossible` → `M3.Comparison.branches` → `Gamma.gamma` → `Gamma.exclude` → `Pairing.pair` → `Pairing.smaller_eq` → `M3.Prepared.pass`
- `M3.Comparison.impossible` → `M3.Comparison.branches` → `Obstruction.onecut`
- `M3.Comparison.impossible` → `M3.Comparison.branches` → `Path.first_failure`
- `M3.Comparison.impossible` → `M3.Comparison.branches` → `Path.first_failure` → `M3.Pair.failure` → `M3.Pair.terminal`
- `M3.Comparison.impossible` → `M3.Comparison.branches` → `Gamma.gamma` → `Gamma.exclude` → `Pairing.pair`
- `M3.Comparison.impossible` → `M3.Comparison.branches` → `Gamma.gamma` → `Gamma.exclude` → `Pairing.pair` → `Pairing.Gamma.nodup` → `M3.Pair.repeated`

## Shared case and HFT

- `Gamma.gamma` → `Gamma.exclude` → `Gamma.Frame.impossible` → `Shared.Data.onepair` → `Shared.Data.collision` → `Shared.Data.parity` → `Shared.Data.primitive`
- `Gamma.gamma` → `Gamma.exclude` → `Gamma.Frame.impossible` → `Shared.Data.onepair` → `Shared.Data.collision` → `Shared.Data.parity`
- `Gamma.gamma` → `Gamma.exclude` → `Gamma.Frame.impossible` → `Shared.Data.onepair` → `Shared.Collision.initial_layer` → `Shared.Collision.first` → `Shared.Fiber.separate` → `Shared.Fiber.identify` → `Shared.EvenPrime.distinguishes`
- `Gamma.gamma` → `Gamma.exclude` → `Gamma.Frame.impossible` → `Shared.Data.onepair` → `Shared.Collision.initial_layer` → `Shared.Collision.first` → `Shared.Fiber.separate` → `Shared.Fiber.identify` → `Shared.EvenPrime.distinguishes` → `HFT.IntegralTree.factor_normal` → `HFT.theorem_HFT`
- `Gamma.gamma` → `Gamma.exclude` → `Gamma.Frame.impossible` → `Gamma.Frame.path` → `Gamma.Frame.interval` → `Gamma.Gate.all_upper` → `Gamma.Gate.common_left` → `Gamma.profile_rigid` → `HFT.noncol`
- `Gamma.gamma` → `Gamma.exclude` → `Gamma.Frame.impossible` → `Gamma.Frame.path` → `Gamma.Frame.interval` → `Gamma.Gate.extend_all` → `Gamma.Gate.extend`

## Cross-side matching

- `Cross.Mixed.impossible` → `Cross.beta_mixed`
- `Cross.Mixed.impossible` → `Cross.beta_mixed` → `Cross.threeback`
- `Cross.Mixed.impossible` → `Many.impossible`
- `Cross.Mixed.impossible` → `Many.impossible` → `Many.late`
- `Cross.Mixed.impossible` → `Many.impossible` → `Many.Network.impossible`
- `Cross.Mixed.impossible` → `Many.impossible` → `Many.Network.impossible` → `GeoRows.rigid`
- `Cross.Mixed.impossible` → `Many.impossible` → `Many.Network.impossible` → `Many.Network.reflect_pair`

## Disjoint lists

- `Disjoint.Alpha.impossible` → `Three.three`
- `Disjoint.Alpha.impossible` → `Disjoint.four_or_more`
- `Disjoint.Alpha.impossible` → `Disjoint.four_or_more` → `Disjoint.smaller` → `Disjoint.room_four` → `Disjoint.budget` → `Disjoint.alpharoom` → `Disjoint.Row.long`

## Alternate proofs and stronger statements

- `NW.ordinaryX_eq_iff_cutU_eq` combines two equivalences used separately in the main proof.
- `FiveDetails.gamder`, `FiveDetails.room` and `FiveDetails.extend` are independent of `Gamma.gamma` and the Main Theorem.
- `Four.four` uses the short bound. It is independent of the long-interval argument and of `Disjoint.four_or_more`, which covers all multiplicities at least four in the main proof.
- `Triangle.twohigh` and `Centroid.feasible_iff` establish the ordinary two-mark calculation and feasibility of the parameters independently of the reconstruction theorem.
- Run `lake env python3 scripts/check.py` after building. The direct edges are recorded in `.lake/check/environment.tsv`.

## Section 3 and rooted graph statements

The library also checks `HFT.unused`, `HFT.missingHFT`, `HFT.orbits` and `HFT.reverse` separately. The main proof can use individual steps of these statements. The final resultant lemmas have their own dependency paths.

### `HFT.theorem_HFT`

Reachable indexed declarations including this entry — 873.

- `HFT.theorem_HFT` → `HFT.index_of_dvd`
- `HFT.theorem_HFT` → `HFT.all_indices`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining` → `HFT.bags`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining` → `HFT.small`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Unused.from_bags`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.Frame.different` → `HFT.Unused.common`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.Frame.different` → `HFT.Unused.common` → `HFT.Unused.descend_one` → `HFT.Unused.alg_max`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining` → `HFT.noquad` → `HFT.noaffine` → `HFT.High.child_required` → `HFT.High.missing`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining` → `HFT.noquad` → `HFT.noaffine`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining` → `HFT.balanced` → `HFT.Half.exclude` → `HFT.Half.all_balanced` → `HFT.parameters`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining` → `HFT.noquad` → `HFT.reflection`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining` → `HFT.noquad`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining` → `HFT.balanced`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.separateHFT`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.cross_width` → `HFT.Low.root_large` → `HFT.Low.natural_partner` → `HFT.Low.shared_large` → `HFT.irrdiff`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.choose_branch` → `HFT.scale`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.choose_branch` → `HFT.directions_at_infinity` → `HFT.WeightFace.power_classes` → `HFT.Galois.degree_orbit`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.remaining` → `HFT.balanced` → `HFT.Half.exclude` → `HFT.Half.all_balanced` → `HFT.Branch.lower_cyclotomic` → `HFT.cyclotomic_pure`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.choose_branch` → `HFT.directions_at_infinity` → `HFT.WeightFace.power_classes` → `HFT.directions`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.choose_branch` → `HFT.directions_at_infinity`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.Frame.realise` → `HFT.Low.Frame.transfer` → `HFT.Low.Frame.sized` → `HFT.Low.Frame.poly`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.Frame.realise` → `HFT.Low.Frame.transfer` → `HFT.Low.Frame.sized` → `HFT.Low.Frame.sharp`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.Frame.realise` → `HFT.Low.Frame.transfer` → `HFT.Low.Frame.sized` → `HFT.Low.Frame.sharp` → `HFT.Low.Frame.degree` → `HFT.Low.rev_dvd`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.Frame.realise` → `HFT.Low.row_gap` → `HFT.resultant_exponent_neg`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.Frame.realise` → `HFT.Low.Frame.transfer` → `HFT.Low.force_equal`
- `HFT.theorem_HFT` → `HFT.all_indices` → `HFT.resultant` → `HFT.Low.Frame.impossible` → `HFT.Low.class_bound`
- `HFT.theorem_HFT` → `HFT.primitive_sign`

### `HFT.unused`

Reachable indexed declarations including this entry — 99.

- `HFT.unused` → `HFT.Unused.from_bags`
- `HFT.unused` → `HFT.Unused.conclude`
- `HFT.unused` → `HFT.Unused.conclude` → `HFT.Unused.common`
- `HFT.unused` → `HFT.Unused.conclude` → `HFT.Unused.alg_max`

### `HFT.missingHFT`

Reachable indexed declarations including this entry — 184.

- `HFT.missingHFT` → `HFT.High.missing`

### `HFT.orbits`

Reachable indexed declarations including this entry — 31.

- `HFT.orbits` → `HFT.Galois.degree_orbit`
- `HFT.orbits` → `HFT.cyclotomic_pure`

### `HFT.reverse`

Reachable indexed declarations including this entry — 362.

- `HFT.reverse` → `HFT.Low.Frame.poly`
- `HFT.reverse` → `HFT.Low.Frame.sharp`
- `HFT.reverse` → `HFT.Low.rev_dvd`
- `HFT.reverse` → `HFT.Low.some_unbounded`

### `HFT.noncol`

Reachable indexed declarations including this entry — 919.

- `HFT.noncol` → `HFT.Profiles.not_collinear` → `HFT.Profiles.nonzero_minor` → `HFT.Profiles.odd_label` → `HFT.IntegralTree.parity_factor` → `HFT.IntegralTree.factor_normal` → `HFT.theorem_HFT`
- `HFT.noncol` → `HFT.Profiles.not_collinear` → `HFT.Profiles.nonzero_minor`
- `HFT.noncol` → `HFT.Profiles.not_collinear` → `HFT.Profiles.nonzero_minor` → `HFT.Profiles.odd_label`

### `Cuts.graph_HFT`

Reachable indexed declarations including this entry — 950.

- `Cuts.graph_HFT` → `Cuts.Represents.iso`
- `Cuts.graph_HFT` → `Cuts.Represents.iso` → `Cuts.Realizes.unique`
- `Cuts.graph_HFT` → `Cuts.from_graph`
- `Cuts.graph_HFT` → `Cuts.cut_sum`
- `Cuts.graph_HFT` → `HFT.theorem_HFT`

### `Cuts.graph_noncol`

Reachable indexed declarations including this entry — 995.

- `Cuts.graph_noncol` → `Cuts.Represents.iso`
- `Cuts.graph_noncol` → `Cuts.Represents.iso` → `Cuts.Realizes.unique`
- `Cuts.graph_noncol` → `Cuts.from_graph`
- `Cuts.graph_noncol` → `Cuts.cutVector_eq`
- `Cuts.graph_noncol` → `HFT.Profiles.not_collinear` → `HFT.Profiles.nonzero_minor` → `HFT.Profiles.odd_label` → `HFT.IntegralTree.parity_factor` → `HFT.IntegralTree.factor_normal` → `HFT.theorem_HFT`
- `Cuts.graph_noncol` → `HFT.Profiles.not_collinear`

### `HFT.Low.matched_multiplicity`

Reachable indexed declarations including this entry — 50.

- `HFT.Low.matched_multiplicity` → `HFT.Low.force_equal`
- `HFT.Low.matched_multiplicity` → `HFT.Low.distinct_lifts`

### `HFT.Low.resultant_vanish`

Reachable indexed declarations including this entry — 7.

- `HFT.Low.resultant_vanish` → `HFT.Low.split_estimate`
- `HFT.Low.resultant_vanish` → `HFT.Low.pair_submultiset`
- `HFT.Low.resultant_vanish` → `HFT.resultant_exponent_neg`
