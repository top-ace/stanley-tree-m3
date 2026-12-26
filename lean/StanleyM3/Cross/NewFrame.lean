module
public import StanleyM3.Cross.Pieces

/-! Reading the contacts from the final segment and assembling the next record. -/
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

variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

variable {g D : ℕ} {U : Fin m → RTree} {T : List RTree}
variable (p₀ : Pieces a m s c k w H J d e δ g D l h u v x y W P U T)

theorem last_profile {T : List RTree} (h : Present z J) (hz : z.order=a)
    (ha : 2*J<a) (ht : route z J=T++[z']) :
    Agree z'.order (slope (a-J) z) (off T*z'.P) := by
  have h₀ := h.spec
  rw [ht,span_append,span,span,add_zero,plug_append] at h₀
  have he : plug T (link z' (lower z J))=z := h₀.2
  have h₁ := sub_order h hz
  have hh := truncate_path T (link z' (lower z J))
  rw [order_link,h₁,add_comm z'.order,he,P_link,← mul_assoc] at hh
  have hd := (((truncate_Q z).mono (by have := h₀.1;omega : a-J+z'.order ≤ z.order)).trans hh).pd (a-J)
  have hp := trunk_degree h
  rw [product,ht,off_append,off,off,mul_one] at hp
  rw [pderiv_mul,Connected.pderiv_of_degree (hp.trans_lt (by omega : J<a-J)),
    zero_mul,zero_add,top_deriv h₁,mul_one,Nat.add_sub_cancel_left] at hd
  exact hd

include p₀

theorem Pieces.read_new (i : Fin m) :
    Agree D (slope (a-J-δ) (x i)) (off (join x J T i)*(U i).P) := by
  have he := last_profile (p₀.actual (p₀.left_mem i)) (p₀.left_order i)
    p₀.next_half (p₀.route_join i)
  rwa [p₀.size_new,← Nat.sub_sub] at he

theorem Pieces.contacts_new (hi : i ≠ t) :
    Starts (heights k x i t-g) ((U i).P-(U t).P) := by
  have he := p₀.distinct_new.ne hi
  have hv := starts (sub_ne_zero.mpr (P_injective.ne he))
  have hh := rho_lt (p₀.size_new t) (p₀.size_new i) (Ne.symm he)
  have hc := (p₀.read_new i).sub ((p₀.read_new t).trans
    ((p₀.earlier_new t i).mul (Agree.refl _ _)))
  rw [← mul_sub,mul_comm] at hc
  have hs := (hv.mul (off_start (join x J T i))).congr (hc.symm.mono (by rw [add_zero];exact hh))
  have hs' := hs.first_eq.symm.trans (p₀.contact i t hi).first_eq
  rw [add_zero] at hs'
  rw [← hs']
  exact hv

theorem Pieces.height_new : H-g<D := by
  obtain ⟨i,t,hi,_⟩ := p₀.achieved
  have he := p₀.distinct_new.ne hi
  have hv := rho_lt (p₀.size_new t) (p₀.size_new i) (Ne.symm he)
  rw [M3.rho,(p₀.contacts_new hi).first_eq] at hv
  exact (Nat.sub_le_sub_right (p₀.between hi).1 g).trans_lt hv

theorem Pieces.assume_room (hh : (m-1)*(J+δ+g)+s+k<w) :
    Record a m s c k w H (J+δ) D (H-g) l h u v x y U (join x J T) := by
  have hg := p₀.gain_bound
  have hk := p₀.endpoint
  have hl := p₀.total
  have hv := p₀.short.trans p₀.reduced
  have hr := p₀.hlt
  refine ⟨p₀.toOpening,by omega,by omega,by omega,by omega,p₀.height_new,p₀.next_half,
    by rwa [Nat.sub_sub_self hg.le],p₀.strict,.inr ⟨by omega,by omega⟩,p₀.size_new,
    p₀.distinct_new,p₀.length_new,p₀.side_new,p₀.earlier_new,fun _ hz => p₀.actual hz,
    p₀.next_pair,p₀.route_join,?_⟩
  intro i t hi
  rw [Nat.sub_sub_self hg.le]
  exact p₀.contacts_new hi

end StanleyM3.Cross
