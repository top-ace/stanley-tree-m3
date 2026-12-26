module
public import StanleyM3.Cross.Dual

/-! Integral interpolation by repeated cancellation in R. The nodal
second-difference formula transfers regular multipliers to any vector
of moments of the desired precision. -/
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

open Pairing (CostLow Op)
variable {L U V M : Fin m → R} {S : Finset (Fin m)} {D : Op} {p' : ℕ}

theorem Dual.carry (h : Dual w L U) (hm : Dual w L (fun i => U i*M i))
    (hs : ∀ i, Starts w (U i*nodal L i)) (hv : Dual n L V) :
    Dual n L (fun i => V i*M i) := by
  suffices ∀ S : Finset (Fin m), (∀ i ∉ S,V i = 0) → Dual n L (fun i => V i*M i) from
    this univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing n V with
  | empty =>
    intro hh j
    simp [show ∀ i,V i=0 from fun i => hh i (by simp),Agree.refl]
  | @insert b S hb ih =>
    intro hz
    let W (i) := V i*(U b*nodal L b) - V i*U i*nodal L i
    have hW : Dual (n+w) L W := (hv.scale (hs b).1).sub (hv.transfer h)
    have hz' (i) (hi : i ∉ S) : W i = 0 := by
      by_cases e : i=b
      · rw [e];unfold W;ring
      simp [W,hz i (by simp [hi,e])]
    have he := (ih hW hz').add (hv.transfer hm)
    apply Dual.cancel _ (hs b)
    convert he using 1
    funext i
    unfold W
    ring

theorem finset_starts {ι : Type} (s : Finset ι) {d : ι → ℕ} {f : ι → R}
    (h : ∀ i ∈ s, Starts (d i) (f i)) :
    Starts (∑ i ∈ s,d i) (∏ i ∈ s,f i) :=
  starts_prod (s:=s.val) (n:=d) (f:=f) (fun i hi => h i (mem_val.mp hi))

theorem Opening.normalized (q : Opening a m s c k w H l h u v x y) (i : Fin m) :
    Starts w (deltaQ x y i*nodal (top a k x) i) := by
  have hn := finset_starts (univ.erase i) (f:=fun j => top a k x i-top a k x j)
    (d:=heights k x i) (fun j hj => q.top_contact (mem_erase.mp hj).1.symm)
  rw [← q.weights i]
  exact (q.diagonal i).mul hn

theorem Tilt.mean_regular (q : Opening a m s c k w H l h u v x y)
    (hD : Tilt a k w n p' l h D) :
    Dual n (top a k x) (fun i => deltaQ x y i * meanD x y D i) := by
  have he := q.dual.carry (M:=sumQ x y) q.mean q.normalized (hD.variation q)
  simpa only [add_sub_cancel_right] using (hD.mixed q).sub he

theorem Dual.project (h : Dual n L V) {b t i : Fin m} (hb : V b=0) (ht : V t=0) :
    Agree n (V i*∏ j ∈ ((univ.erase i).erase b).erase t,(L i-L j)) 0 := by
  have hh := (h.erase (((univ.erase i).erase b).erase t)).no_power
  rw [sum_eq_single_of_mem i (mem_univ _)] at hh
  · exact hh
  intro j _ hji
  by_cases ej : j=b
  · rw [ej,hb,zero_mul]
  by_cases et : j=t
  · rw [et,ht,zero_mul]
  rw [prod_eq_zero (mem_erase.mpr ⟨et,mem_erase.mpr ⟨ej,mem_erase.mpr
    ⟨hji,mem_univ _⟩⟩⟩) (sub_self _),mul_zero]

theorem Opening.two_zero (q : Opening a m s c k w H l h u v x y)
    {t : Fin m} (h : Dual n (top a k x) (fun j => deltaQ x y j*U j))
    (hb : U b=0) (ht : U t=0) (hbt : b ≠ t) (hib : i ≠ b) (hit : i ≠ t)
    (hd : d+w ≤ n+heights k x i b+heights k x i t) : Agree d (U i) 0 := by
  let S := ((univ.erase i).erase b).erase t
  have hv := finset_starts S (f:=fun j => top a k x i - top a k x j)
    (d:=heights k x i) (fun j hj => q.top_contact
      (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hj))).1.symm)
  have h₁ := h.project (b:=b) (t:=t) (i:=i) (by rw [hb,mul_zero]) (by rw [ht,mul_zero])
  have h₂ := q.weights i
  rw [rowSum,← sum_erase_add _ _ (mem_erase.mpr ⟨hib.symm,mem_univ _⟩ : b ∈ univ.erase i),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hbt.symm,mem_erase.mpr
      ⟨hit.symm,mem_univ _⟩⟩ : t ∈ (univ.erase i).erase b)] at h₂
  have hh : d+(orders x y i+∑ j ∈ S,heights k x i j) ≤ n := by
    unfold orders heights S
    unfold heights at hd
    omega
  apply cancel_weight ((q.diagonal i).mul hv)
  rw [← mul_assoc,mul_comm (U i)]
  exact h₁.mono hh

end StanleyM3.Cross
