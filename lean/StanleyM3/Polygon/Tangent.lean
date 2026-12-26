module
public import StanleyM3.Polygon.Completion
public import StanleyM3.Moments.Labels

/-! A simultaneous normalization of the extra directions. After any
generic linear projection their values are proportional to the
barycentric weights, with a common proportionality factor. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ} {A U W : Fin m → V} {F G : Form} {s t : List Form}
variable {D : Fin m → Fin m → V} {i j : Fin m} {d e : V}

def Good (D : Fin m → Fin m → V) (d : V) : Prop :=
  ∀ i j, det d (D i j) ≠ 0

theorem generic (h : ∀ i j, D i j ≠ 0) : ∃ d, Good D d := by
  let bad := univ.image fun p : Fin m × Fin m => (D p.1 p.2).2 / (D p.1 p.2).1
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset bad
  refine ⟨(1,r),fun i j he => ?_⟩
  have hv : (D i j).2 = r * (D i j).1 := by simpa [det,sub_eq_zero] using he
  have hx : (D i j).1 ≠ 0 := by
    intro hh
    exact h i j (Prod.ext hh (by rw [hv,hh,mul_zero];rfl))
  exact hr (mem_image.mpr ⟨(i,j),mem_univ _,(div_eq_iff hx).mpr hv⟩)

def product (D : Fin m → Fin m → V) (d : V) (i : Fin m) :=
  ∏ j, -det d (D i j)

def tangent (A U : Fin m → V) (d : V) (i : Fin m) : V :=
  (-(product (slots A U) d i)⁻¹) • U i

theorem Good.nonzero (hd : Good D d) (i : Fin m) : product D d i ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hd i j)

theorem normalized (hd : Good (slots A U) d) : Parallel U (tangent A U d) :=
  fun i => ⟨_,neg_ne_zero.mpr (inv_ne_zero (hd.nonzero i)),rfl⟩

theorem product_common (h : Filled A U) (e d : V) (i j : Fin m) :
    product (slots A U) e i / product (slots A U) d i =
    product (slots A U) e j / product (slots A U) d j := by
  obtain ⟨p,hp⟩ := h.same i j
  rw [product,product,product,product,← prod_div_distrib,← prod_div_distrib]
  conv_rhs => rw [← Equiv.prod_comp p]
  apply prod_congr rfl
  intro k _
  obtain ⟨t,ht,he⟩ := parallel_nonzero (h.slot_ne i k) (h.slot_ne j (p k)) (hp k)
  rw [he,det_scale,det_scale,neg_div_neg_eq,neg_div_neg_eq,mul_div_mul_left _ _ ht]

theorem projected (T : Fin m → V) (hij : i ≠ j) :
    val F (A i) - val F (A j) = -det F.dir (slots A T i j) := by
  rw [Disjoint.Plot.val,Disjoint.Plot.val,slots_off T hij,det_sub,neg_sub,add_sub_add_right_eq_sub]

theorem Good.project (h : Good (slots A U) F.dir) : Function.Injective (val F ∘ A) := by
  intro i j he
  by_contra hij
  have hz := projected (A:=A) (F:=F) U hij
  exact (neg_ne_zero.mpr (h i j)) (hz.symm.trans (sub_eq_zero.mpr he))

theorem tangent_identity (A U : Fin m → V) (F : Form) (d : V) (i : Fin m) :
    det F.dir (tangent A U d i) *
        (∏ j ∈ univ.erase i, (val F (A i) - val F (A j))) =
      product (slots A U) F.dir i / product (slots A U) d i := by
  have hv : ∏ j ∈ univ.erase i, (val F (A i) - val F (A j)) =
      ∏ j ∈ univ.erase i, -det F.dir (slots A U i j) :=
    prod_congr rfl fun j hj => projected U (mem_erase.mp hj).1.symm
  rw [hv,tangent,det_scale,div_eq_mul_inv]
  conv_rhs => rw [product,← mul_prod_erase _ _ (mem_univ i),slots_self]
  ring

theorem moments (h : Filled A U) (d : V) (hg : Good (slots A U) F.dir)
    (hn : n+1 < m) : ∑ i, det F.dir (tangent A U d i) * val F (A i)^n = 0 := by
  let k : Fin m := ⟨0,by omega⟩
  let r := product (slots A U) F.dir k / product (slots A U) d k
  have he (i) : det F.dir (tangent A U d i) = r * Moments.alpha (val F ∘ A) i := by
    rw [show r = _ from (product_common h F.dir d k i),← tangent_identity,mul_assoc]
    have h₁ := Moments.alpha_cancel hg.project i
    rw [mul_comm] at h₁
    simp only [Function.comp_apply] at h₁
    rw [h₁,mul_one]
  simp_rw [he,mul_assoc]
  rw [← mul_sum]
  have hz := Moments.weighted_power hg.project (show n < m by omega)
  rw [ite_eq_right (by omega)] at hz
  exact mul_eq_zero_of_right _ hz

end StanleyM3.Polygon
