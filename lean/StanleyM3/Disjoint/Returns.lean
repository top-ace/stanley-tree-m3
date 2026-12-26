module
public import StanleyM3.Disjoint.Paths

/-! Completion terms for all earlier hosts of a marked path.
Their geometric variations gain the order of the final frame. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path
variable {a m s c k b d i j e n : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

def pathProd (x : RTree) (b : ℕ) := geom (Path.product x b)
def returned (x : RTree) (b : ℕ) (w : RTree) :=
  geom (Path.plug (route x b) w).Q - pathProd x b * geom w.P

theorem path_zero (x : RTree) (b : ℕ) : (pathProd x b).coeff 0 = 1 := geom_zero (product_zero ..)

theorem path_step (hc : Consecutive x i j) (hb : i+j ≤ x.order) :
    pathProd x j = pathProd x i * geom (lastSeg j x).P := by
  rw [pathProd,pathProd,Path.product,Path.product,(lastSeg_eq hc hb).1,off_append,off,off,
    mul_one,map_mul]

theorem returned_step (hc : Consecutive x i j) (hb : i+j ≤ x.order) (w : RTree) :
    returned x j w = returned x i (link (lastSeg j x) w) + pathProd x j * geom w.U := by
  rw [returned,returned,(lastSeg_eq hc hb).1,plug_append,path_step hc hb,P_link,
    map_mul,Q_eq w,map_add]
  simp only [Path.plug]
  ring

theorem returns (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : 2*j < a) (ha : Present x j)
    (hp : ∀ i ≤ j, Similar n (route x i) (route y i)) (hw : w.order = z.order)
    (q : Alpha a m s c k l h u v) :
    Close (w.order+n) (returned x j w) (returned y j z) := by
  induction j using Nat.strong_induction_on generalizing w z with
  | ind j ih =>
    by_cases he : j = 0
    · subst j
      have eq (u v : RTree) : returned u 0 v = geom v.U := by
        simp only [returned,route_zero,Path.plug,pathProd,Path.product,off,map_one,one_mul,
          Q_eq,map_add,add_sub_cancel_left]
      rw [eq,eq,geom_U hw]; exact Close.refl ..
    obtain ⟨i,hc⟩ := previous ha (Nat.pos_of_ne_zero he)
    have hc' := q.table.consecutive q.maximal hb hx hy hc
    have hij := hc.2.2.1
    have hx' : i+j ≤ x.order := by rw [q.maximal _ hx]; omega
    have hy' : i+j ≤ y.order := by rw [q.maximal _ hy]; omega
    have ho : (link (lastSeg j x) w).order = (link (lastSeg j y) z).order := by
      rw [order_link,order_link,(lastSeg_eq hc hx').2.2.1,(lastSeg_eq hc' hy').2.2.1,hw]
    have hi := ih i hij (by omega) hc.1 (fun _ h => hp _ (h.trans hij.le)) ho
    have hu : X^w.order ∣ geom w.U := by
      rw [U,geom_pure (complete_pure ..)]
      exact dvd_mul_left _ _
    have hp' : Close n (pathProd x j) (pathProd y j) := (hp _ le_rfl).product
    rw [returned_step hc hx',returned_step hc' hy',← geom_U hw]
    exact (hi.mono (by rw [order_link]; omega)).add
      (by rw [Nat.add_comm]; exact hp'.times hu)

theorem current_return (r : Record q) (hp : Prior r r.d)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close (r.d+r.geo)
      (geom (upper x r.b).Q - pathProd x r.b) (geom (upper y r.b).Q - pathProd y r.b) := by
  have hg := returns hx hy (j := r.b-r.d) (n := r.geo)
    (by have := r.half; omega) (r.cut _ hx).1
    (fun _ hi => (hp _ hx _ hy _ (hi.trans_lt (r.cut _ hx).2.2.1)).mono r.geo_lt.le)
    ((r.order hx).trans (r.order hy).symm) q
  have he (w : RTree) (hw : w ∈ l+h) :
      geom (upper w r.b).Q - pathProd w r.b = returned w (r.b-r.d) (r.seg w) := by
    rw [(r.segment_eq hw).2.2.2,path_step (r.cut _ hw) (by
      rw [q.maximal _ hw]; have := r.half; omega)]
    rfl
  rw [he _ hx,he _ hy]
  rwa [r.order hx] at hg

theorem common_upper (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : 2*j < a)
    (ha : Present x j) (hj : 0 < j) (hp : ∀ i ≤ j, Similar n (route x i) (route y i))
    (q : Alpha a m s c k l h u v) :
    Close n (geom (upper x j).Q) (geom (upper y j).Q) := by
  obtain ⟨i,hc⟩ := previous ha hj
  have hc' := q.table.consecutive q.maximal hb hx hy hc
  have hij := hc.2.2.1
  have hx' : i+j ≤ x.order := by rw [q.maximal _ hx]; omega
  have hy' : i+j ≤ y.order := by rw [q.maximal _ hy]; omega
  have he : Close n (pathProd x j) (pathProd y j) := (hp _ le_rfl).product
  rw [path_step hc hx',path_step hc' hy'] at he
  have hh : Close n (pathProd x i) (pathProd y i) := (hp _ hij.le).product
  have ht := he.left_cancel hh (by rw [path_zero]; exact one_ne_zero)
  rw [(lastSeg_eq hc hx').2.2.2,(lastSeg_eq hc' hy').2.2.2]
  exact (hp _ hij.le).plug ((lastSeg_eq hc hx').2.2.1.trans
    (lastSeg_eq hc' hy').2.2.1.symm) ht


theorem lower_close (q : Alpha a m s c k l h u v) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hj : 2*j < a) (ha : Present x j) (hn : n ≤ k)
    (hs : Close n (pathProd x j) (pathProd y j)) :
    Close n (geom (Path.lower x j).P) (geom (Path.lower y j).P) := by
  have ha' : Present y j := (show Present x j = Present y j from
    q.table.present q.maximal hj _ hx _ hy).mp ha
  have hu := q.half
  have hh (w) (hw : w ∈ l+h) (hp : Present w j) :
      Close k (geom w.P) (pathProd w j * geom (Path.lower w j).P) := by
    rw [pathProd,← map_mul]
    exact geom_close ((remove_path hp).mono (by rw [q.maximal _ hw]; omega))
  have he : Agree k x.P y.P := fun i hi => q.common i hi _ hx _ hy
  have hb := ((hh x hx ha).symm.trans (geom_close he)).trans (hh y hy ha')
  exact (hb.mono hn).left_cancel hs (by rw [path_zero]; exact one_ne_zero)

theorem Record.current_path (r : Record q) (hx : x ∈ l+h) :
    pathProd x r.b = pathProd x (r.b-r.d) * geom (r.seg x).P :=
  path_step (r.cut _ hx) (by rw [q.maximal _ hx]; have := r.half; omega)

theorem Record.leading (r : Record q) (hp : Prior r r.d) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (pathProd x r.b).coeff r.geo - (pathProd y r.b).coeff r.geo = r.γ x - r.γ y := by
  have hs : Close r.d (pathProd x (r.b-r.d)) (pathProd y (r.b-r.d)) :=
    (hp _ hx _ hy _ (r.cut _ hx).2.2.1).product
  have he := hs.mul_right (geom (r.seg x).P)
  have hg := r.geo_agree hx hy
  rw [map_sub] at hg
  rw [r.current_path hx,r.current_path hy,he.coeff r.geo_lt,← coeff_sub,← mul_sub,
    left_edge _ _ hg,path_zero,one_mul,coeff_sub,geom_coeff,geom_coeff]
  rfl

theorem Record.lower_pair (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close (r.geo+1) (pathProd x r.b * geom (Path.lower x r.b).P)
      (pathProd y r.b * geom (Path.lower y r.b).P) := by
  have hn := tr.geo_lt
  have hh (w) (hw : w ∈ l+h) :
      Close k (geom w.P) (pathProd w r.b * geom (Path.lower w r.b).P) := by
    rw [pathProd,← map_mul]
    exact geom_close ((remove_path (r.present hw)).mono (by
      rw [q.maximal _ hw]; have := q.half; have := r.half; omega))
  have he : Agree k x.P y.P := fun i hi => q.common i hi _ hx _ hy
  exact (((hh x hx).symm.trans (geom_close he)).trans (hh y hy)).mono hn

theorem Record.lower_leading (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (geom (Path.lower x r.b).P).coeff r.geo - (geom (Path.lower y r.b).P).coeff r.geo =
      -(r.γ x - r.γ y) := by
  have hs : Close r.geo (pathProd x r.b) (pathProd y r.b) := (r.current tr.prior hx hy).product
  have hl := lower_close q hx hy r.half (r.present hx) tr.geo_lt.le hs
  have he := hs.edge (geom (Path.lower x r.b).P)
  have h₁ := (Record.lower_pair tr hx hy).coeff (Nat.lt_succ_self _)
  rw [r.leading tr.prior hx hy,geom_zero (P_zero _),mul_one,h₁] at he
  have h₂ := hl.edge (pathProd y r.b)
  rw [mul_comm _ (pathProd y r.b),mul_comm _ (pathProd y r.b),path_zero,mul_one] at h₂
  linear_combination -he - h₂


end StanleyM3.Disjoint
