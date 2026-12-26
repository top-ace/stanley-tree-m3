module
public import StanleyM3.Disjoint.Inside

/-! The mixed derivative recursion for two high marks. The ordinary
quadratic coefficient for a repeated mark is half of this derivative.
The recursion itself needs no distinction between equal and unequal marks. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
variable {a m s c k i j e n b : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {F G : R}

theorem geo_complete (F : R) (b : ℕ) :
    geom (complete b F) = C (X * ∑ i ∈ range b, (geom F).coeff i) * X^b := by
  rw [geom_pure (complete_pure ..)]
  congr 2
  simp only [complete,map_sum,map_mul,HFT.High.bar_p,geom_coeff,mul_sum]

theorem close_layer (h : Close n (geom F) (geom G)) (b : ℕ) :
    Close n (geom (layer F b)) (geom (layer G b)) := by
  rw [geom_layer,geom_layer]
  rcases lt_or_ge b n with hb|hb
  · rw [h.coeff hb]; exact Close.refl ..
  exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hb) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ hb) _)

theorem close_complete (h : Close n (geom F) (geom G)) (b : ℕ) :
    Close n (geom (complete b F)) (geom (complete b G)) := by
  rw [geo_complete,geo_complete]
  rcases lt_or_ge b n with hb|hb
  · rw [sum_congr rfl (fun i (hi : i ∈ range b) => h.coeff ((mem_range.mp hi).trans hb))]
    exact Close.refl ..
  exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hb) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ hb) _)

def deriv (i : ℕ) (x : RTree) := geom (pderiv i x.Q)
def mix (i j : ℕ) (x : RTree) := geom (pderiv j (pderiv i x.Q))

theorem double_host (x : RTree) (hi : 0 < i) (hj : 0 < j) (hb : i+j ≤ x.order) :
    pderiv j (pderiv i x.Q) =
      pderiv j (pderiv i x.P) + (layer (pderiv j x.P) (x.order-(i+j)) +
        (layer (pderiv i x.P) (x.order-(i+j)) +
          complete (x.order-(i+j)) (pderiv j (pderiv i x.P)))) := by
  rw [Q_eq,U,map_add,Connected.pderiv_complete _ hi (by omega),map_add,map_add,
    Connected.pderiv_layer,ite_eq_left (by omega),Connected.pderiv_complete _ hj (by omega),
    Nat.sub_sub]

structure MarkPair (n i j : ℕ) (x y : RTree) : Prop where
  first : Close n (deriv i x) (deriv i y)
  second : Close n (deriv j x) (deriv j y)
  both : Close n (mix i j x) (mix i j y)

theorem at_link_mark (hs : Close n (geom w.P) (geom z.P)) (hi : w.order < i)
    (ho : x.order = y.order) (hw : w.order = z.order) (hk : i ≤ x.order)
    (hn : n ≤ w.order+x.order-i)
    (hx : Close n (deriv i x) (deriv i y)) :
    Close n (deriv i (link w x)) (deriv i (link z y)) := by
  have h₁ := geom_close ((mark_link w x hi hk).mono hn)
  have h₂ := geom_close ((mark_link z y (i := i) (by omega) (by omega)).mono (show n ≤ _ by omega))
  rw [map_mul] at h₁ h₂
  exact (h₁.trans (hs.mul hx)).trans h₂.symm

theorem ordinary_one (w x : RTree) (hi : w.order < i) :
    pderiv i (link w x).P = w.P * pderiv i x.Q := by
  rw [P_link,pderiv_mul,Connected.pderiv_of_degree (w.P_degree.trans hi),zero_mul,zero_add]

theorem ordinary_two (w x : RTree) (hi : w.order < i) (hj : w.order < j) :
    pderiv j (pderiv i (link w x).P) = w.P * pderiv j (pderiv i x.Q) := by
  rw [ordinary_one w x hi,pderiv_mul,Connected.pderiv_of_degree (w.P_degree.trans hj),
    zero_mul,zero_add]

theorem MarkPair.step (h : MarkPair n i j x y) (hs : Close n (geom w.P) (geom z.P))
    (ho : x.order = y.order) (hw : w.order = z.order)
    (hi : w.order < i) (hj : w.order < j) (hi' : i ≤ x.order) (hj' : j ≤ x.order)
    (hn : n ≤ w.order+x.order-i) (hn' : n ≤ w.order+x.order-j) :
    MarkPair n i j (link w x) (link z y) := by
  refine ⟨at_link_mark hs hi ho hw hi' hn h.first,at_link_mark hs hj ho hw hj' hn' h.second,?_⟩
  have ht : (link w x).order = (link z y).order := by rw [order_link,order_link,hw,ho]
  rcases le_or_gt (i+j) (link w x).order with hb|hb
  · have h₁ : Close n (geom (pderiv i (link w x).P)) (geom (pderiv i (link z y).P)) := by
      rw [ordinary_one w x hi,ordinary_one z y (by omega),map_mul,map_mul]
      exact hs.mul h.first
    have h₂ : Close n (geom (pderiv j (link w x).P)) (geom (pderiv j (link z y).P)) := by
      rw [ordinary_one w x hj,ordinary_one z y (by omega),map_mul,map_mul]
      exact hs.mul h.second
    have h₃ : Close n (geom (pderiv j (pderiv i (link w x).P)))
        (geom (pderiv j (pderiv i (link z y).P))) := by
      rw [ordinary_two w x hi hj,ordinary_two z y (by omega) (by omega),map_mul,map_mul]
      exact hs.mul h.both
    rw [mix,mix,double_host _ (by omega) (by omega) hb,
      double_host _ (by omega) (by omega) (hb.trans_eq ht),ht]
    simp only [map_add]
    exact h₃.add ((close_layer h₂ _).add ((close_layer h₁ _).add (close_complete h₃ _)))
  rw [mix,mix,quadratic_zero rfl hb (by rw [order_link]; omega),
    quadratic_zero ht.symm hb (by rw [order_link]; omega)]
  exact Close.refl ..


variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

theorem local_frame (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hb : b ≤ r.b) (hc : Consecutive x e b) :
    Close r.geo (geom (lastSeg b x).P) (geom (lastSeg b y).P) := by
  have he := hc.2.2.1
  have hh := r.half
  have hc' := q.table.consecutive q.maximal (by omega) hx hy hc
  have h₁ : Close r.geo (pathProd x b) (pathProd y b) := (r.current_head tr.prior hx hy hb).product
  rw [path_step hc (by rw [q.maximal _ hx]; omega),path_step hc' (by rw [q.maximal _ hy]; omega)] at h₁
  exact h₁.left_cancel (r.current_head tr.prior hx hy (he.le.trans hb)).product
    (by rw [path_zero]; exact one_ne_zero)

theorem lift_pair (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : r.b < i) (hj : r.b < j) (hi' : i ≤ a-r.b) (hj' : j ≤ a-r.b)
    (hn : n ≤ r.geo) (hb : b ≤ r.b) (ha : Present x b)
    (hg : MarkPair n i j (Path.lower x b) (Path.lower y b)) : MarkPair n i j x y := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hz : b = 0
    · simpa only [hz,lower_zero] using hg
    obtain ⟨e,hc⟩ := previous ha (Nat.pos_of_ne_zero hz)
    have he := hc.2.2.1
    have hh := r.half
    have hc' := q.table.consecutive q.maximal (by omega) hx hy hc
    obtain ⟨_,hl,ho,_⟩ := lastSeg_eq hc (by rw [q.maximal _ hx]; omega)
    obtain ⟨_,hl',ho',_⟩ := lastSeg_eq hc' (by rw [q.maximal _ hy]; omega)
    have hx' := ha.add_order.trans (q.maximal _ hx)
    have hy' := hc'.2.1.add_order.trans (q.maximal _ hy)
    have hd : e ≤ r.b-r.d := le_of_not_gt fun he' =>
      (r.cut _ hx).2.2.2 e he' (he.trans_le hb) hc.1
    have := r.geo_lt
    have := r.size
    apply ih e he (by omega) hc.1
    rw [hl,hl']
    apply hg.step ((local_frame tr hx hy hb hc).mono hn) <;> omega

theorem twohigh_order (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : r.b < i) (hj : r.b < j) (hi' : i ≤ a-r.b) (hj' : j ≤ a-r.b)
    (hij : a-r.b < i+j) (hn : n ≤ r.geo)
    (hv : Close n (deriv i (Path.lower x r.b)) (deriv i (Path.lower y r.b)))
    (hw : Close n (deriv j (Path.lower x r.b)) (deriv j (Path.lower y r.b))) :
    Close n (mix i j x) (mix i j y) := by
  have hxy : Close n (mix i j (Path.lower x r.b)) (mix i j (Path.lower y r.b)) := by
    rw [mix,mix,quadratic_zero (r.lower_order hx) hij hi',quadratic_zero (r.lower_order hy) hij hi']
    exact Close.refl ..
  exact (lift_pair tr hx hy hi hj hi' hj' hn le_rfl (r.present hx) ⟨hv,hw,hxy⟩).both

theorem mix_bound (ho : x.order = a) (i j : ℕ) :
    (mix i j x).natDegree ≤ a-(i+j) := by
  have he := pd_bound (pd_bound ((bounds x).1.trans_eq ho) i) j
  rw [Nat.sub_sub] at he
  exact Polynomial.natDegree_map_le.trans he

theorem twohigh_eq (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : r.b < i) (hj : r.b < j) (hi' : i ≤ a-r.b) (hj' : j ≤ a-r.b)
    (hij : a-r.b < i+j) (hn : n ≤ r.geo) (hg : a-(i+j)<n)
    (hv : Close n (deriv i (Path.lower x r.b)) (deriv i (Path.lower y r.b)))
    (hw : Close n (deriv j (Path.lower x r.b)) (deriv j (Path.lower y r.b))) :
    mix i j x = mix i j y := by
  have he := twohigh_order tr hx hy hi hj hi' hj' hij hn hv hw
  ext d : 2
  rcases lt_or_ge d n with hd|hd
  · exact he.coeff hd
  rw [coeff_eq_zero_of_natDegree_lt ((mix_bound (q.maximal _ hx) i j).trans_lt (hg.trans_le hd)),
    coeff_eq_zero_of_natDegree_lt ((mix_bound (q.maximal _ hy) i j).trans_lt (hg.trans_le hd))]



theorem local_deriv (r : Record q) (hx : x ∈ l+h) (e : ℕ) :
    deriv (a-(r.b+e)) (Path.lower x r.b) = markAt (Path.lower x r.b) e := by
  rw [deriv,markAt,E,r.lower_order hx,Nat.sub_sub]

theorem local_quiet (tr : Trail q strong r) (hs : r.Quiet e) (he : e ≤ r.geo)
    (hb : 2*e < a-r.b) (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ e) :
    Close e (deriv (a-(r.b+i)) (Path.lower x r.b)) (deriv (a-(r.b+i)) (Path.lower y r.b)) := by
  have hs' : r.Quiet i := fun j hj => hs j (hj.trans hi)
  have hv := r.corrected_common tr hs' (hi.trans he) (by omega) _ hx _ hy
  rw [Record.corrected,Record.corrected] at hv
  rw [local_deriv r hx,local_deriv r hy,Close,show markAt (Path.lower x r.b) i -
    markAt (Path.lower y r.b) i = r.defect i y - r.defect i x by linear_combination hv]
  · unfold Record.defect
    split
    · rename_i hi'
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    simp

theorem twohigh_quiet (tr : Trail q strong r) (hs : r.Quiet e) (he : e ≤ r.geo)
    (hb : 2*e < a-r.b) (hr : 2*r.b+e < a) (hp : 0 < e)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ e) (hj : j ≤ e) :
    mix (a-(r.b+i)) (a-(r.b+j)) x = mix (a-(r.b+i)) (a-(r.b+j)) y := by
  apply twohigh_eq tr hx hy (n := e) _ _ _ _ _ he _
    (local_quiet tr hs he hb hx hy hi) (local_quiet tr hs he hb hx hy hj)
  all_goals omega


end StanleyM3.Disjoint
