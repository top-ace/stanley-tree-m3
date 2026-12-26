module
public import StanleyM3.Cross.Related

/-! A new upper variation is forced by the inverse profiles whenever
the end of the next interval precedes every diagonal order. -/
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
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

def level (x : Fin m → RTree) (J e : ℕ) (b i : Fin m) :=
  layer (product (x b) J-product (x i) J) e

theorem third_index (hm : 3 ≤ m) (h : b ≠ t) : ∃ i : Fin m,i ≠ b ∧ i ≠ t := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((univ.erase b).erase t).card by
    rw [two_zeros h (by omega)];omega)
  exact ⟨i,(mem_erase.mp (mem_of_mem_erase hi)).1,(mem_erase.mp hi).1⟩

include q

theorem Record.local_base (b i : Fin m) :
    Agree d (product (x i) J) (off (P b)*(W i).P) := by
  rw [q.left_trunk]
  exact (q.earlier i b).mul (Agree.refl _ _)

theorem Record.local_difference (b i : Fin m) :
    Agree d (slope (a-J) (x b)-slope (a-J) (x i)) (((W b).P-(W i).P)*off (P b)) := by
  have he (j) := (q.first (q.left_mem j)).trans (q.local_base b j)
  rw [mul_comm, mul_sub]
  exact (he b).sub (he i)

theorem Record.level_pair :
    ∃ b t : Fin m,b ≠ t ∧ level x J e b t ≠ 0 := by
  obtain ⟨b,t,hbt,he⟩ := q.achieved
  have hs := q.trunk_start hbt
  rw [heights,← he,Nat.sub_sub_self q.reduced] at hs
  exact ⟨b,t,hbt,hs.2⟩

theorem Record.local_low (b i : Fin m) :
    Agree e (slope (a-J) (x b)-slope (a-J) (x i)) 0 := by
  by_cases hi : b=i
  · rw [hi,sub_self];exact Agree.refl _ _
  exact (q.slope_contact hi).1.mono (q.drop_bounds hi).1

def Next (_q : Record a m s c k w H J d e l h u v x y W P) :=
  ∀ i : Fin m,J+e < orders x y i

variable (hc : Next q) (hk : Known l h J e)
include hc

theorem Record.at_end : Reach a m s c k w H J d e e l h u v x y W P :=
  ⟨q,q.positive_e,le_rfl,fun i => (hc i).le⟩

include hk

theorem Record.local_next (b i : Fin m) :
    Agree d (slope (a-J-e) (x i)) (off (P b)*(W i).P *
      (E (lower (x b) J) e+level x J e b i)) := by
  have hv := q.transfer (q.left_mem i) (q.at_end hc).beyond
  rw [q.next_formula hk b] at hv
  rw [level,layer_sub]
  exact (hv.mono (by omega)).trans ((q.local_base b i).mul (Agree.refl _ _))

theorem Record.local_pair (b i t : Fin m) :
    Agree (e+d) ((slope (a-J-e) (x b)-slope (a-J-e) (x i))*
      (slope (a-J) (x b)-slope (a-J) (x t)))
      ((off (P b)*(W b).P * E (lower (x b) J) e -
        off (P b)*(W i).P * (E (lower (x b) J) e+level x J e b i))*
        (((W b).P-(W t).P)*off (P b))) := by
  have hv := q.local_next hc hk b b
  rw [show level x J e b b=0 by simp [level,layer],add_zero] at hv
  have hh := q.local_difference b t
  apply product_congr (hv.sub (q.local_next hc hk b i)) hh _
    ((hh.symm.mono q.height.le).trans (q.local_low b t))
  by_cases hi : b=i
  · rw [hi,sub_self];exact Agree.refl _ _
  exact (agree_sub.mpr ((q.at_end hc).control hk |>.bound b i hi)).mono (q.drop_bounds hi).1

theorem Record.local_ratio (b i t : Fin m) :
    Agree (e+d) (((W b).P-(W i).P)*(W t).P*level x J e b t)
      (((W b).P-(W t).P)*(W i).P*level x J e b i) := by
  have p := q.at_end hc
  have hv := q.join_minor (p.control hk)
    (fun i => p.matched_eq i (hk _ (q.left_mem i) _ (q.right_mem i)) (hc i))
    (by omega) b i t
  have he : Agree (e+d)
      ((slope (a-J-e) (x b)-slope (a-J-e) (x i))*(slope (a-J) (x b)-slope (a-J) (x t)))
      ((slope (a-J-e) (x b)-slope (a-J-e) (x t))*(slope (a-J) (x b)-slope (a-J) (x i))) := by
    rw [← agree_sub]
    convert hv using 1
    unfold triangle col
    ring
  have hh := (q.local_pair hc hk b i t).symm.trans (he.trans (q.local_pair hc hk b t i))
  apply Agree.cancel (H:=off (P b)*off (P b)) _ (by
    simpa using (off_start (P b)).mul (off_start (P b)))
  rw [← agree_sub] at hh ⊢
  convert hh using 1
  ring

theorem Record.needed : False := by
  obtain ⟨b,t,hbt,ht⟩ := q.level_pair
  obtain ⟨i,hib,hit⟩ := third_index q.three hbt
  exact inverse_clash (q.size b) (q.size i) (q.size t) (q.inj.ne hib.symm) (q.inj.ne hbt)
    (q.inj.ne hit) ht (layer_pure _ _) (layer_pure _ _) (q.local_ratio hc hk b i t)

end StanleyM3.Cross
