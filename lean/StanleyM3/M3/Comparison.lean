module
public import StanleyM3.M3.Terminal
public import StanleyM3.Centroid.Window
public import StanleyM3.NW.Main
public import StanleyM3.Cuts.RootIso
public import StanleyM3.Connected.Bounds
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open SimpleGraph Cuts
open scoped Classical

/-- Counterexample data. The strict second maximum gives the two upper bounds. -/
structure Comparison (a m s c : ℕ) (l h u v : Multiset RTree) : Prop extends Pair a m s l h u v where
  smaller : c < a
  small : ∀ z ∈ u+v, z.order ≤ c
  child : ∀ z ∈ l+h, ∀ w ∈ z.children, w.order ≤ c

theorem Comparison.swap (q : Comparison a m s c l h u v) : Comparison a m s c h l v u :=
  ⟨q.toPair.swap,q.smaller, by rw [add_comm];exact q.small, by rw [add_comm];exact q.child⟩

theorem Pair.node_ne (q : Pair a m s l h u v) : node (l+u) ≠ node (h+v) :=
  fun e => q.diff (by simpa using congrArg children e)

theorem Comparison.K_bound (q : Comparison a m s c l h u v) :
    (Connected.K l h u v).natDegree < c := by
  refine Connected.degree_lt q.maximal q.child q.small q.eqU ?_ q.node_ne
  rw [P_node,P_node,forest_add,forest_add]
  have := q.three
  have : a ≤ (m-1)*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ m-1 by omega)
  exact q.interval a (by omega)

theorem Comparison.lt_of_common (q : Comparison a m s c l h u v) (e : u = v) : s < c := by
  rw [← q.totL]
  exact Connected.common_total_lt (congrArg forest e) q.node_ne q.K_bound

theorem split_lists (b : Centroid.Bounds x a m c) :
    ∃ l u : Multiset RTree, x.children = l + u ∧ l.card = m ∧
      (∀ z ∈ l, z.order = a) ∧ (∀ z ∈ u, z.order < a) ∧
      (∀ z ∈ u, z.order ≤ c) ∧ (∀ z ∈ l, ∀ w ∈ z.children, w.order ≤ c) := by
  let p := fun z : RTree => z.order = a
  refine ⟨x.children.filter p, x.children.filter (fun z => ¬ p z),
    (Multiset.filter_add_not p _).symm, b.count, fun z hz => (Multiset.mem_filter.mp hz).2,
    ?_,?_,fun z hz => b.grand z (Multiset.mem_filter.mp hz).1⟩
  · intro z hz
    obtain ⟨h,h'⟩ := Multiset.mem_filter.mp hz
    exact lt_of_le_of_ne (b.le _ h) h'
  intro z hz
  obtain ⟨h,h'⟩ := Multiset.mem_filter.mp hz
  exact b.small _ h (lt_of_le_of_ne (b.le _ h) h')

variable {V W : Type} [Fintype V] [Fintype W] {T : SimpleGraph V} {T' : SimpleGraph W}

/-- No equality of orders or a choice of centroids is assumed. -/
theorem reduce_graphs (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (he : NW.X T = NW.X T') (hne : ¬ Nonempty (T ≃g T')) :
    ∃ l h u v : Multiset RTree,
      Comparison (Centroid.a T) (Centroid.m T) (Fintype.card V - Centroid.m T*Centroid.a T - 1)
        (Centroid.c T) l h u v := by
  obtain ⟨o,o',x,y,hx,hy,ho,hU,b,b'⟩ :=
    Centroid.window hT hT' hm ((NW.X_eq_iff_cutU_eq hT hT').mp he)
  obtain ⟨l,u,el,cl,hl,hu,hc,hg⟩ := split_lists b
  obtain ⟨h,v,eh,ch,hh,hv,hc',hg'⟩ := split_lists b'
  have ex : node (l+u) = x := by rw [← el,node_children]
  have ey : node (h+v) = y := by rw [← eh,node_children]
  have xx := hx.agrees.2.1
  have yy := xx.trans ho
  rw [← ex,order_node,total_add,total_equal hl,cl] at xx
  rw [← ey,order_node,total_add,total_equal hh,ch] at yy
  refine ⟨l,h,u,v,⟨⟨Centroid.a_pos hT hm,hm,cl,ch,hl,hh,hu,hv,by omega,by omega,
    by rwa [ex,ey],?_⟩,Centroid.c_lt hT hm,?_,?_⟩⟩
  · intro e
    have hxy : x = y := ex.symm.trans ((congrArg node e).trans ey)
    rw [← hxy] at hy
    exact hne ⟨(hx.iso hy).choose⟩
  · intro z hz; exact (Multiset.mem_add.mp hz).elim (hc _) (hc' _)
  intro z hz; exact (Multiset.mem_add.mp hz).elim (hg _) (hg' _)

theorem Pair.m_lt (q : Pair a m s l h u v) : m < a := by
  have he := q.terminal (k:=1) (fun x _ y _ i hi => by
    rw [show i=0 by omega,P_zero,P_zero])
  simpa using he

theorem large_m (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (ha : Centroid.a T ≤ Centroid.m T) (he : NW.X T = NW.X T') : Nonempty (T ≃g T') := by
  by_contra hne
  obtain ⟨_,_,_,_,q⟩ := reduce_graphs hT hT' hm he hne
  exact q.m_lt.not_ge ha

end StanleyM3.M3
