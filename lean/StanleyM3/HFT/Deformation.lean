module
public import StanleyM3.HFT.SpecialFiber
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem low_sub (sx : Short j x) (sy : Short j y) (hx : x.order = r) (hy : y.order = r)
    (hj : j < r) (ha : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    cut j (y.U - x.U) = y.U - x.U := by
  have h := translated_same hx hy ha
  rw [translated_eq hx sx hj,translated_eq hy sy hj] at h
  rw [map_sub]
  linear_combination -h

theorem low_delta (sx : Short j x) (sy : Short j y) (hx : x.order = r) (hy : y.order = r)
    (hj : j < r) (ha : ∀ i, j < i → y.L.coeff i = x.L.coeff i) :
    LowPoly (j+1) (y.D-x.D) := by
  rw [D_eq,D_eq,add_sub_add_comm,← map_sub]
  apply ((low_core sy).sub (low_core sx)).add
  unfold LowPoly
  rw [Polynomial.map_C]
  exact congrArg C (low_sub sx sy hx hy hj ha)

theorem diagonal_delta (hne : x ≠ y) (ho : x.order = y.order)
    (hl : LowPoly (j+1) (y.D-x.D)) :
    ((y.D-x.D).map (cut j).toRingHom).map barR ≠ 0 ∧ diagonal j (y.D-x.D) = 0 := by
  change (y.D-x.D).map (cut j).toRingHom = _ at hl
  constructor
  · rw [hl,Polynomial.map_sub]
    exact sub_ne_zero.mpr (fun e => hne (barred_injective e.symm))
  change ((y.D-x.D).map (barR.comp (cut j).toRingHom)).eval 0 = 0
  rw [← Polynomial.map_map,hl,Polynomial.map_sub,eval_sub,← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero,coeff_map,coeff_map,D_eq,D_eq,coeff_add,coeff_add,
    core_zero,core_zero,zero_add,zero_add,coeff_C_zero,coeff_C_zero,same_bar_U ho,sub_self]

/-- Replace the common free constant by the expression at a root of x. -/
def model (r : ℕ) (x y : RTree) : R[X][X] :=
  if y.order = r then y.L.map C + C (C (y.U - x.U) - x.L) else y.D.map C

def special (r : ℕ) (y : RTree) : ℚ[X][X] :=
  if y.order = r then stripped y else barred y

omit [CharZero E] in
theorem model_at (hj : j < r) (sx : Short j x) (ho : x.order = r)
    (ht : (x.D.map π).IsRoot t)
    (hy : y.order = r ∧ Short j y ∧ (∀ i, j < i → y.L.coeff i = x.L.coeff i) ∨ y.order ≤ j) :
    (model r x y).map (point π j t) = y.D.map π ∧
    (model r x y).map (diagonal j) = special r y := by
  have h {S : Type} [CommRing S] (φ : R →+* S) (a : S) :
      (point φ j a).comp C = φ.comp (cut j).toRingHom := by
    apply RingHom.ext
    intro b
    change ((C b).map _).eval a = _
    rw [Polynomial.map_C,eval_C]
  unfold model special diagonal
  rcases hy with ⟨he,sy,ha⟩|he
  · rw [ite_eq_left he,ite_eq_left he]
    have h₁ {S : Type} [CommRing S] (φ : R →+* S) (a : S) :
        (model r x y).map (point φ j a) =
          y.L.map φ + C (φ (y.U - x.U) - (x.L.map φ).eval a) := by
      rw [model,ite_eq_left he,Polynomial.map_add,Polynomial.map_C,Polynomial.map_map,h,
        ← Polynomial.map_map,cut_core sy,map_sub]
      change _ + C (((C _).map _).eval a - (x.L.map _).eval a) = _
      rw [Polynomial.map_C,eval_C,← Polynomial.map_map,cut_core sx]
      change _ + C (φ (cut j _) - _) = _
      rw [low_sub sx sy ho he hj ha]
    simp only [model,ite_eq_left he] at h₁
    rw [h₁,h₁]
    rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at ht
    rw [D_eq,Polynomial.map_add,Polynomial.map_C,map_sub π,map_sub barR,same_bar_U (he.trans ho.symm),
      sub_self,← coeff_zero_eq_eval_zero,coeff_map,core_zero,map_zero,sub_zero,map_zero,add_zero]
    exact ⟨by rw [eq_neg_of_add_eq_zero_left ht,sub_neg_eq_add,sub_add_cancel],rfl⟩
  rw [ite_eq_right (by omega : y.order ≠ r),ite_eq_right (by omega : y.order ≠ r),
    Polynomial.map_map,Polynomial.map_map,h,h,← Polynomial.map_map,← Polynomial.map_map
      (p := y.D) (f := (cut j).toRingHom) (g := barR),cut_tree he]
  exact ⟨rfl,rfl⟩


def Descends {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
    (φ : A →+* B) (ψ : A →+* S) := ∀ a, φ a = 0 → ψ a = 0

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
variable {φ : A →+* B} {ψ : A →+* S}

theorem Descends.poly (h : Descends φ ψ) {P Q : A[X]} (e : P.map φ = Q.map φ) :
    P.map ψ = Q.map ψ := by
  ext i
  rw [coeff_map,coeff_map,← sub_eq_zero,← map_sub]
  apply h
  rw [map_sub,← coeff_map,← coeff_map,e,sub_self]

theorem Descends.dvd (h : Descends φ ψ) {P Q : A[X]} (hm : P.Monic)
    (e : P.map φ ∣ Q.map φ) : P.map ψ ∣ Q.map ψ := by
  rw [← modByMonic_eq_zero_iff_dvd (hm.map _),← map_modByMonic _ hm] at e ⊢
  exact (h.poly (e.trans (Polynomial.map_zero _).symm)).trans (Polynomial.map_zero _)

theorem point_descends (hi : Independent π r) (hj : j < r)
    (hne : x ≠ y) (ho : x.order = y.order) (hl : LowPoly (j+1) (y.D-x.D))
    (hir : Irreducible ((y.D-x.D).map (coord π j)))
    (hx : (x.D.map π).IsRoot t) (hy : (y.D.map π).IsRoot t) :
    Descends (point π j t) (diagonal j) := by
  obtain ⟨hn,hz⟩ := diagonal_delta hne ho hl
  have ht : point π j t (y.D-x.D) = 0 := by
    change ((y.D-x.D).map (π.comp (cut j).toRingHom)).eval t = 0
    change (y.D-x.D).map (cut j).toRingHom = _ at hl
    rw [← Polynomial.map_map,hl,Polynomial.map_sub,eval_sub,IsRoot.def.mp hy,IsRoot.def.mp hx,sub_self]
  exact fun _ he => transfer_at hi hj hir ht hn hz he

end StanleyM3.HFT.Low
