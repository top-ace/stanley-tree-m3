module
public import StanleyM3.Gamma.NoCommonQ

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path

/-- A position in the next interval. Only upper types strictly before it
are assumed common. No simultaneous assertion through the endpoint. -/
structure Gate (g : Data a m s k l h u) (x y : Fin m → RTree) (q w b j : ℕ) : Prop
    extends Frame g x y q w where
  base : Segment g b
  prior : CommonUpper (l+h) (j-1)
  start : k ≤ b
  later : b < j
  short : j ≤ b+k
  cap : j ≤ (m-2)*k
  early : j ≤ q

theorem upper_plug {p q : List RTree} (h : q ≠ []) : upperPath (p++q) = plug p (upperPath q) := by
  induction p with
  | nil => rfl
  | cons z p ih => simp [upperPath,plug,ih,h]

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem past : k < j := p.start.trans_lt p.later
theorem positive : 0 < j := g.positive.trans p.past
theorem half : 2*j < a := (p.common_cut p.base p.short p.cap).1
theorem space : q+j<a := (p.common_cut p.base p.short p.cap).2
theorem last_layer : j-b ≤ k := by have := p.short;omega

theorem between {r t : RTree} (hr : r ∈ l+h) (ht : t ∈ l+h) :
    SameThrough r t (j-1) := p.prior.same hr ht ((g.maximal r hr).trans (g.maximal t ht).symm)

theorem present_all {t : RTree} (ht : t ∈ l+h) :
    Present t j ↔ Present g.base j :=
  iff_of_eq (p.table.present g.maximal p.half t ht _ (by simp [g.mem]))

theorem above_base (hp : Present g.base j) {t : RTree} (ht : t ∈ l+h) :
    ∃ z : RTree, z.order=j-b ∧ upper t j=plug (route g.base b) z := by
  obtain ⟨r,he,_,hs⟩ := nested_positions (p.base.actual ht) ((p.present_all ht).mpr hp) p.later.le
    (by rw [g.maximal _ ht];have := p.half;have := p.later;omega)
  have hr : r ≠ [] := by intro h;rw [h,span] at hs;have := p.later;omega
  refine ⟨upperPath r,(order_upper hr).trans hs,?_⟩
  rw [upper,he,upper_plug hr,(p.base.shared ht).route_eq le_rfl
    (by rw [g.left _ g.mem];exact p.base.half.le)]

theorem pair_diff (i : Fin m) :
    slope (a-j) (y i)-slope (a-j) (x i) =
      (label j (y i)-label j (x i)) + (extra (y i) j-extra (x i) j) := by
  have h₁ := g.right _ (p.memR i)
  have h₂ := g.left _ (p.memL i)
  rw [slope,slope,← E_eq h₁,← E_eq h₂]
  exact (p.between (p.inR i) (p.inL i)).first_eq p.positive
    (p.half.trans_eq h₁.symm) ((p.pair_agree i).mono p.early)

theorem same_code (i : Fin m)
    (ha : Agree (j-b) (slope (a-j) (y i)) (slope (a-j) (x i))) :
    code (y i) j = code (x i) j := by
  apply code_eq_iff.mpr
  refine ⟨(p.present_all (p.inR i)).trans (p.present_all (p.inL i)).symm,fun hy => ?_⟩
  have hp := (p.present_all (p.inR i)).mp hy
  have hx := (p.present_all (p.inL i)).mpr hp
  have hh := agree_sub.mpr ha
  rw [p.pair_diff,extra,extra,ite_eq_left hy,ite_eq_left hx] at hh
  have ht : Agree (j-b) (upper (y i) j).P (upper (x i) j).P := by
    intro r hr
    have he := layers_agree hh hr
    rw [Connected.layer_add,Path.layer_sub,label,label,upper_low _ (by omega),upper_low _ (by omega),
      sub_zero,zero_add,Path.layer_sub,sub_eq_zero,truncate_Q _ _ (by rw [hy.upper_order p.positive];omega),
      truncate_Q _ _ (by rw [hx.upper_order p.positive];omega)] at he
    exact he
  obtain ⟨v,hv,hy'⟩ := p.above_base hp (p.inR i)
  obtain ⟨u,hu,hx'⟩ := p.above_base hp (p.inL i)
  rw [hy',hx',← hv] at ht
  rw [hx',hy',restore_segment _ (hv.trans hu.symm) ht]

end Gate

end StanleyM3.Gamma
