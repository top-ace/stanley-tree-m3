module
public import StanleyM3.Cross.SiteBook

/-! Euler identity for a free layer in the upper mark degree. Its projected constant term vanishes by the original weight interval. -/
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

open Pairing (eraseChanged erase_cost)

def radial (a r n : ℕ) (F : R) := p a*pderiv a F+p r*pderiv r F-n*F

theorem radial_top (hr : r≠a) (F : R) (n : ℕ) :
    pderiv a (radial a r (n+1) F)=radial a r n (pderiv a F) := by
  simp only [radial,map_sub,map_add,pderiv_mul,p,pderiv_X_self,pderiv_X_of_ne hr,
    MvPolynomial.pderiv_comm a r]
  simp
  ring

theorem radial_mark (hr : r≠a) (F : R) (n : ℕ) :
    pderiv r (radial a r (n+1) F)=radial a r n (pderiv r F) := by
  simp only [radial,map_sub,map_add,pderiv_mul,p,pderiv_X_self,pderiv_X_of_ne (Ne.symm hr),
    MvPolynomial.pderiv_comm r a]
  simp
  ring

theorem radial_zero (hp : 0<r) (hr : r<a) (hh : Agree (w+1) F 0)
    (ha : pderiv a (radial a r n (part (freePrice a (a-r)) w F))=0)
    (hz : pderiv r (radial a r n (part (freePrice a (a-r)) w F))=0) :
    radial a r n (part (freePrice a (a-r)) w F)=0 := by
  let c := freePrice a (a-r)
  have h₀ : eraseChanged c (radial a r n (part c w F))=radial a r n (part c w F) := by
    apply HFT.unchanged
    intro i hi
    have hx : i≠a := by rintro rfl;exact avoids ha hi
    have ht : i≠r := by rintro rfl;exact avoids hz hi
    have he : c i=i := by simp [c,freePrice,price,Nat.sub_sub_self hr.le,hx,ht]
    simp [p,he]
  have h₁ := congrArg (fun P : R[X] => P.coeff w) (erase_cost c F)
  rw [coeff_map,coeff_map,show (wt F).coeff w=0 from layers_agree hh (Nat.lt_succ_self _),
    map_zero] at h₁
  change eraseChanged c (part c w F)=0 at h₁
  have h₂ : eraseChanged c (p a)=0 := by simp [p,eraseChanged,c,price_a,show 0≠a by omega]
  have h₃ : eraseChanged c (p r)=0 := by
    simp [p,eraseChanged,c,freePrice,price,Nat.sub_sub_self hr.le,hr.ne,hp.ne]
  change radial a r n (part c w F)=0
  rw [← h₀,radial,map_sub,map_add,map_mul,map_mul,map_mul,h₁,h₂,h₃]
  ring

theorem radial_layer (hp : 0<j) (hj : j<a) (hw : w<a)
    (hm : MarkBound a (a-j) (n+1) F) (hl : Agree (n*a+1) F 0) :
    radial a (a-j) n (part (freePrice a j) w F)=0 := by
  have hx := price_a a j
  have hz : freePrice a j (a-j)=0 := price_last (by omega) hp _
  have ht : a-j≠a := by omega
  induction n generalizing F with
  | zero =>
    have ha : pderiv a F=0 := hm 1 0 rfl
    have hr : pderiv (a-j) F=0 := hm 0 1 rfl
    rw [radial,zero_part hx,zero_part hz,ha,hr]
    simp [part]
  | succ n ih =>
    have h₁ := hl.pd a
    have h₂ := hl.pd (a-j)
    rw [Nat.succ_mul,map_zero] at h₁ h₂
    have hv := ih hm.top (h₁.mono (by omega))
    have hz' := ih hm.next (h₂.mono (by omega))
    have hh := hl.mono (show w+1≤(n+1)*a+1 by rw [Nat.succ_mul];omega)
    convert radial_zero (a:=a) (n:=n+1) (by omega : 0<a-j) (by omega) hh _ _ using 1
    · rw [Nat.sub_sub_self hj.le]
    · rw [Nat.sub_sub_self hj.le,radial_top ht,zero_part hx,hv]
    rw [Nat.sub_sub_self hj.le,radial_mark ht,zero_part hz,hz']

end StanleyM3.Cross
