module
public import StanleyM3.Disjoint.Projection

/-! Old contacts at a pair of rows, including the possible loss of
the v term when both the spacing and the old contact are minimal. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (At)
variable {a m n i j s c k w e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

structure Touch (r : Record q) (x y : RTree) (i : ℕ) : Prop where
  left : x ∈ l+h
  right : y ∈ l+h
  low : r.geo ≤ i
  high : i+2 ≤ r.d
  close : Close i (r.slope y) (r.slope x)
  hit : (r.slope y-r.slope x).coeff i ≠ 0

theorem contact (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : r.seg y ≠ r.seg x) : ∃ i, Touch r x y i := by
  have hh := r.slope_contact tr hy hx hn
  unfold Close at hh
  rw [X_pow_dvd_iff] at hh
  push Not at hh
  let i := Nat.find hh
  obtain ⟨hi,hn⟩ := Nat.find_spec hh
  change i < r.d-1 at hi
  have he : Close i (r.slope y) (r.slope x) := X_pow_dvd_iff.mpr fun j hj =>
    not_not.mp (fun hn => Nat.find_min hh hj ⟨by omega,hn⟩)
  have hg : r.geo ≤ i := le_of_not_gt fun h => hn (X_pow_dvd_iff.mp (r.slope_agree tr hy hx) _ h)
  exact ⟨i,hx,hy,hg,by omega,he,hn⟩

theorem cross_contact (tr : Trail q strong r) (hd : r.disjoint) (hx : x ∈ l) (hy : y ∈ h) :
    ∃ i, Touch r x y i := contact tr (by simp [hx]) (by simp [hy]) (hd _ hx _ hy).symm

namespace Touch
variable (ht : Touch r x y i)
include ht

theorem pos : 0 < i := r.positive.trans_le ht.low
theorem bound (tr : Trail q strong r) : i < k := by have := ht.high; have := tr.small; omega
theorem L_close (tr : Trail q strong r) : Close i (r.L y) (r.L x) :=
  ((r.slope_difference tr ht.right ht.left).symm.mono (by have := ht.high; omega)).dvd ht.close

theorem L_head (tr : Trail q strong r) :
    (r.L y-r.L x).coeff i = (r.slope y-r.slope x).coeff i :=
  (r.slope_difference tr ht.right ht.left).symm.coeff (by have := ht.high; omega)

theorem gamma_head (tr : Trail q strong r) (hi : i = r.geo) :
    r.γ y-r.γ x = (r.slope y-r.slope x).coeff i := by
  rw [← ht.L_head tr,hi,coeff_sub]
  exact (r.leading tr.prior ht.right ht.left).symm

theorem gamma_eq (tr : Trail q strong r) : r.γ y = r.γ x ↔ r.geo < i := by
  constructor
  · intro he
    exact ht.low.lt_of_ne (fun h => ht.hit (by rw [← ht.gamma_head tr h.symm,he,sub_self]))
  intro hh
  apply sub_eq_zero.mp
  rw [← r.leading tr.prior ht.right ht.left]
  exact sub_eq_zero.mpr ((ht.L_close tr).coeff hh)

theorem R_close (tr : Trail q strong r) : Close i (r.Rseg y) (r.Rseg x) := by
  have he := ht.L_close tr
  rw [Record.L,Record.L,r.current_path ht.right,r.current_path ht.left] at he
  have hp : Close r.d (pathProd y (r.b-r.d)) (pathProd x (r.b-r.d)) :=
    (tr.prior _ ht.right _ ht.left _ (r.cut _ ht.right).2.2.1).product
  exact he.left_cancel (hp.mono (by have := ht.high; omega)) (by rw [path_zero]; exact one_ne_zero)

theorem R_head (tr : Trail q strong r) :
    (r.Rseg y-r.Rseg x).coeff i = (r.slope y-r.slope x).coeff i := by
  have hp : Close r.d (pathProd y (r.b-r.d)) (pathProd x (r.b-r.d)) :=
    (tr.prior _ ht.right _ ht.left _ (r.cut _ ht.right).2.2.1).product
  rw [← ht.L_head tr,Record.L,Record.L,r.current_path ht.right,r.current_path ht.left,
    coeff_sub _ _ i,coeff_sub _ _ i,(hp.mul_right _).coeff (by have := ht.high; omega),
    ← coeff_sub (pathProd _ _ * _),← mul_sub]
  rw [left_edge _ _ (ht.R_close tr),path_zero,one_mul,coeff_sub]

end Touch

theorem local_delta (r : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (he : r.corrected e y = r.corrected e x) :
    deriv (a-(r.b+e)) (Path.lower y r.b) - deriv (a-(r.b+e)) (Path.lower x r.b) =
      r.defect e x - r.defect e y := by
  rw [local_deriv r hx,local_deriv r hy]
  unfold Record.corrected at he
  linear_combination he

theorem quad_eq (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (he : e ≤ r.geo) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : r.corrected e y = r.corrected e x) : r.quad e y = r.quad e x := by
  have := hb.outer
  have := hb.inner
  have := hb.second
  have hd : Close e (deriv (a-(r.b+e)) (Path.lower y r.b))
      (deriv (a-(r.b+e)) (Path.lower x r.b)) := by
    rw [Close,local_delta r hx hy hs]
    unfold Record.defect
    split
    · exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    exact dvd_sub (dvd_zero _) (dvd_zero _)
  exact twohigh_eq tr hy hx (by omega) (by omega) (by omega) (by omega) (by omega)
    he (by omega) hd hd

namespace Touch
variable (ht : Touch r x y i)
include ht

theorem defect_close (tr : Trail q strong r) : Close i (r.defect e x) (r.defect e y) := by
  unfold Record.defect
  split
  · rename_i hh
    rcases ht.low.eq_or_lt with he|he
    · rw [hh,he]
      exact Close.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _)
    rw [(ht.gamma_eq tr).mpr he]; exact Close.refl ..
  exact Close.refl ..

theorem defect_head (tr : Trail q strong r) (e : ℕ) :
    (r.defect e x-r.defect e y).coeff i =
      if e=r.geo ∧ i=r.geo then -(r.slope y-r.slope x).coeff i else 0 := by
  unfold Record.defect
  by_cases he : e=r.geo
  · rw [ite_eq_left he,ite_eq_left he,← sub_mul,← map_sub,coeff_C_mul_X_pow]
    by_cases hi : i=r.geo
    · rw [ite_eq_left (hi.trans he.symm),ite_eq_left (And.intro he hi),
        ← ht.gamma_head tr hi,neg_sub]
    rw [ite_eq_right (show i ≠ e by omega),ite_eq_right (by simp [hi])]
  rw [ite_eq_right he,ite_eq_right he,ite_eq_right (by simp [he]),sub_zero,coeff_zero]

theorem B_relation (_tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hs : r.corrected e y = r.corrected e x) :
    Close (r.d+e) (r.B e y - r.B e x)
      ((r.L y-r.L x) * (r.corrected e y - r.defect e y) +
        r.L x * (r.defect e x - r.defect e y)) := by
  have he := (r.corrected_transfer ht.right hb.outer).sub (r.corrected_transfer ht.left hb.outer)
  rw [hs] at *
  convert he using 1
  ring

theorem B_close (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hs : r.corrected e y = r.corrected e x) : Close i (r.B e y) (r.B e x) := by
  have he := (ht.B_relation tr hb hs).mono (show i ≤ r.d+e by have := ht.high; omega)
  exact he.dvd (dvd_add (dvd_mul_of_dvd_left (ht.L_close tr) _)
    (dvd_mul_of_dvd_right (ht.defect_close tr) _))

theorem B_head (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hp : 0 < e) (hs : r.corrected e y = r.corrected e x) :
    (r.B e y - r.B e x).coeff i = (r.slope y-r.slope x).coeff i *
      ((r.corrected e x).coeff 0 - (if e=r.geo ∧ i=r.geo then 1 else 0)) := by
  have he := (ht.B_relation tr hb hs).coeff (show i < r.d+e by have := ht.high; omega)
  have h₀ : (r.defect e y).coeff 0 = 0 := by
    rw [Record.defect]
    split
    · rw [coeff_C_mul_X_pow,ite_eq_right hp.ne]
    rw [coeff_zero]
  rw [he,coeff_add,edge _ _ (ht.L_close tr),ht.L_head tr,left_edge _ _ (ht.defect_close tr),
    ht.defect_head tr e,Record.L,path_zero,one_mul,hs,coeff_sub (r.corrected e x),h₀]
  split <;> ring

end Touch



namespace Touch
variable (ht : Touch r x y i)
include ht

theorem data_close (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hp : 0 < e) (he : e ≤ r.geo) (hs : r.corrected e y = r.corrected e x) :
    Close i (r.dataAt e y) (r.dataAt e x) :=
  Record.data_close hb hp ht.left ht.right (ht.bound tr).le ht.close (ht.B_close tr hb hs)
    (by rw [quad_eq tr hb he ht.left ht.right hs]; exact Close.refl ..)

theorem data_head (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hp : 0 < e) (he : e ≤ r.geo) (hs : r.corrected e y = r.corrected e x)
    (Z V : K[X]) :
    r.out e Z V ((r.dataAt e y-r.dataAt e x).coeff i) =
      (Z + V*C (emb ((r.corrected e x).coeff 0 - (if e=r.geo ∧ i=r.geo then 1 else 0)))) *
        C (emb ((r.slope y-r.slope x).coeff i)) := by
  rw [Record.projected hb hp Z V ht.left ht.right (ht.bound tr),ht.B_head tr hb hp hs,
    quad_eq tr hb he ht.left ht.right hs,sub_self,coeff_zero,map_zero emb,map_zero C,mul_zero,add_zero,
    map_mul,map_mul]
  ring

theorem data_order (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hp : 0 < e) (he : e ≤ r.geo) (hs : r.corrected e y = r.corrected e x) :
    (r.dataAt e y-r.dataAt e x).natTrailingDegree = i ∧ r.dataAt e y-r.dataAt e x ≠ 0 := by
  have he' := ht.data_head tr hb hp he hs 1 0
  rw [zero_mul,add_zero,one_mul] at he'
  obtain ⟨hh,_,hn⟩ := lead_projection (ht.data_close tr hb hp he hs) he'
    (C_ne_zero.mpr (emb_ne ht.hit))
  exact ⟨hh,hn⟩

end Touch


end StanleyM3.Disjoint
