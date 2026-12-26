module
public import StanleyM3.Cross.Directions

/-! Pair of reference slopes. After subtracting the affine part, the
remaining column has two zero coordinates. Projecting to one more entry
gains the two remaining contacts of the triangle. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {e : ℕ} {t : Fin m} {L U V : Fin m → R}

def triangle (L U : Fin m → R) (b t i : Fin m) :=
  (U i-U b)*(L t-L b) - (U t-U b)*(L i-L b)

theorem triangle_zero (L U : Fin m → R) (b t : Fin m) :
    triangle L U b t b = 0 ∧ triangle L U b t t = 0 := by
  simp [triangle]

theorem Dual.triangle (h : Dual w L U) (hv : Dual (w-e) L (fun i => U i*V i))
    (hl : Agree d (L t) (L b)) (hh : Agree (d-e) (V t) (V b)) :
    Dual (w+d-e) L (fun i => U i*Cross.triangle L V b t i) := by
  have h₁ := (hv.sub ((h.mul (V b)).bound (Nat.sub_le _ _))).scale (agree_sub.mpr hl)
  have h₂ := (h.linear_mul (L b)).scale (agree_sub.mpr hh)
  convert (h₁.bound (show w+d-e ≤ w-e+d by omega)).sub (h₂.bound (by omega)) using 1
  funext i
  unfold Cross.triangle
  ring

def meanSlope (r : ℕ) (x y : Fin m → RTree) (i : Fin m) := slope r (x i)+slope r (y i)

theorem heights_symm (k : ℕ) (x : Fin m → RTree) (i t : Fin m) :
    heights k x i t=heights k x t i := contact_symm _ _ _

variable (q : Opening a m s c k w H l h u v x y) (hr : Controlled a k r e x y)
include q hr

theorem Controlled.minor (htb : t ≠ b) (hib : i ≠ b) (hit : i ≠ t) :
    Agree (heights k x i b+heights k x i t+heights k x t b-e)
      (triangle (top a k x) (meanSlope r x y) b t i) 0 := by
  have he := q.dual.triangle (V:=meanSlope r x y) (e:=e) (t:=t) (b:=b)
    (hr.mean_dual q) (agree_sub.mp (q.top_contact htb).1) (hr.mean_contact q _ _ htb)
  obtain ⟨hb,ht⟩ := triangle_zero (top a k x) (meanSlope r x y) b t
  by_cases hh : heights k x i b+heights k x i t+heights k x t b ≤ e
  · exact fun j hj => by omega
  exact q.two_zero he hb ht htb.symm hib hit (by omega)

theorem Controlled.ratio (htb : t ≠ b) (hib : i ≠ b) :
    Agree (heights k x i b+heights k x t b+1-e)
      ((meanSlope r x y i-meanSlope r x y b)*(top a k x t-top a k x b))
      ((meanSlope r x y t-meanSlope r x y b)*(top a k x i-top a k x b)) := by
  by_cases hit : i=t
  · subst i;exact Agree.refl _ _
  have hi := q.hpos.trans_le (q.between hit).1
  exact agree_sub.mp ((hr.minor q htb hib hit).mono (by omega))

theorem Controlled.move (htb : t ≠ b) (hib : i ≠ b) (he : e ≤ heights k x t b)
    (ht : Starts (heights k x t b-e) (meanSlope r x y t-meanSlope r x y b)) :
    e ≤ heights k x i b ∧ Starts (heights k x i b-e)
      (meanSlope r x y i-meanSlope r x y b) := by
  have hp := ht.mul (q.top_contact hib)
  have hh := hp.congr ((hr.ratio q htb hib).symm.mono (by omega))
  have hv := starts (left_ne_zero_of_mul hh.ne)
  have he' := (hv.mul (q.top_contact htb)).first_eq.symm.trans hh.first_eq
  rw [starts_iff] at hv
  rw [starts_iff]
  exact ⟨by omega,hv.1,by omega⟩

theorem Controlled.propagate (htb : t ≠ b) (he : e ≤ heights k x t b)
    (ht : Starts (heights k x t b-e) (meanSlope r x y t-meanSlope r x y b))
    (i j : Fin m) (hi : i ≠ j) : e ≤ heights k x i j ∧
      Starts (heights k x i j-e) (meanSlope r x y i-meanSlope r x y j) := by
  by_cases hj : j=b
  · subst j;exact hr.move q htb hi he ht
  obtain ⟨he',hh⟩ := hr.move q htb hj he ht
  have hh' := hh.neg
  rw [neg_sub,heights_symm k x j b] at hh'
  rw [heights_symm] at he'
  exact hr.move q (Ne.symm hj) hi he' hh'

theorem Controlled.mean_iff (hd : d < k) :
    Starts d (meanSlope r x y i-meanSlope r x y b) ↔
      Starts d (slope r (x i)-slope r (x b)) := by
  have h₁ := ((hr.pairs i).mono (show k ≤ orders x y i by have := (q.order_bounds i).1;omega)).symm
  have h₂ := ((hr.pairs b).mono (show k ≤ orders x y b by have := (q.order_bounds b).1;omega)).symm
  have he : Agree (d+1) (meanSlope r x y i-meanSlope r x y b)
      ((slope r (x i)-slope r (x b))*2) := by
    convert ((((Agree.refl _ _).add h₁).sub ((Agree.refl _ _).add h₂)).mono hd) using 1
    · rfl
    ring
  have hp : Starts 0 (2:R) := starts_zero.mpr (by rw [show (2:R)=1+1 by ring,layer,map_add,map_one,coeff_add];norm_num)
  exact ⟨fun h => starts_cancel (h.congr he) hp,fun h => (h.mul hp).congr he.symm⟩

theorem Controlled.accelerate (htb : t ≠ b) (he : e ≤ heights k x t b)
    (ht : Starts (heights k x t b-e) (slope r (x t)-slope r (x b)))
    (i j : Fin m) (hi : i ≠ j) : e ≤ heights k x i j ∧
      Starts (heights k x i j-e) (slope r (x i)-slope r (x j)) := by
  have hs := (hr.mean_iff q (by have := (q.between htb).2;omega :
    heights k x t b-e < k)).mpr ht
  obtain ⟨h₁,h₂⟩ := hr.propagate q htb he hs i j hi
  exact ⟨h₁,(hr.mean_iff q (by have := (q.between hi).2;omega)).mp h₂⟩

end StanleyM3.Cross
