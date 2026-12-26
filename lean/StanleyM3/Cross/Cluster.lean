module
public import StanleyM3.Cross.Fibre

/-! Grouping the slope product by its leading values. -/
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

open Pairing (shift WeightAt)

theorem Opening.distinct_groups (z : Opening a m s c k w H l h u v x y) (b : Fin m) :
    2 ≤ (classes (points k H x b)).card := by
  have hh := z.gamma_varies
  push Not at hh
  obtain ⟨i,j,hij⟩ := hh
  exact one_lt_card.mpr ⟨_,class_mem i,_,class_mem j,
    fun e => hij (by unfold points at e; exact sub_right_injective e)⟩

theorem clustered {f D : Fin m → R} (hd : ∀ i, D i ≠ 0) (hb : B ∈ classes f)
    (he : ∑ i ∈ fibre f B,D i = 0) : 2 ≤ (fibre f B).card := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hb
  have h₀ : i ∈ fibre f B := mem_filter.mpr ⟨mem_univ _,hi⟩
  have h₁ := card_pos.mpr (show (fibre f B).Nonempty from ⟨i,h₀⟩)
  by_contra! h₂
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (fibre f B).card=1 by omega)
  rw [hj,sum_singleton] at he
  exact hd j he

def grouped (a k H : ℕ) (x y : Fin m → RTree) (b : Fin m) (B : R) :=
  shiftedProd H (centeredSlope a k (x b) y) (fibre (points k H x b) B)

theorem grouped_prod (a k H : ℕ) (x y : Fin m → RTree) (b : Fin m) :
    ∏ B ∈ classes (points k H x b), grouped a k H x y b B =
      shiftedProd H (centeredSlope a k (x b) y) univ := by
  unfold grouped shiftedProd fibre
  exact prod_fiberwise_of_maps_to (fun i _ => class_mem i) _

theorem grouped_order (k H : ℕ) (x : Fin m → RTree) (b : Fin m) :
    ∑ B ∈ classes (points k H x b), (fibre (points k H x b) B).card*H = m*H := by
  rw [← sum_mul,fibre_total]

theorem centered_at (z : Opening a m s c k w H l h u v x y)
    {r : Fin m → RTree} (hr : ∀ i, r i ∈ l+h)
    (hg : ∀ i, gamma k H (r i) = gamma k H (x i)) (b i : Fin m) :
    WeightAt (centeredSlope a k (x b) r i) H (-points k H x b i) := by
  refine ⟨agree_sub.mpr (z.initial_column.agree _ (hr i) _ (z.left_mem b)),?_⟩
  rw [centeredSlope,z.slope_layer (z.left_mem b) (hr i) z.hlt,hg,points,neg_sub]

theorem grouped_layer (z : Opening a m s c k w H l h u v x y)
    {r : Fin m → RTree} (hr : ∀ i, r i ∈ l+h)
    (hg : ∀ i, gamma k H (r i) = gamma k H (x i)) (b : Fin m) (B : R) :
    OnLayer (grouped a k H x r b B) ((fibre (points k H x b) B).card*H)
      ((X*C (shift H)-C B)^(fibre (points k H x b) B).card) := by
  apply shifted_layer
  intro i hi
  have hh := centered_at z hr hg b i
  rwa [(mem_filter.mp hi).2] at hh

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.group_degree (b : Fin m) (he : ¬Function.Injective (points k H x b))
    (hf : B ∈ classes (points k H x b)) (n : ℕ) :
    (Pairing.focus n (grouped a k H x x b B-grouped a k H x y b B)).natDegree+1 <
      (fibre (points k H x b) B).card := by
  have hs := fibre_moment (D:=jump k x y) he (fun j hj => jump_moment z.toOpening b hj) hf
  have hd : ∀ i, jump k x y i ≠ 0 := fun i => sub_ne_zero.mpr (z.different i)
  apply fibre_degree _ _ (clustered hd hf hs)
  symm
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  exact Eq.trans (sum_congr rfl fun i _ => by
    rw [centeredSlope,centeredSlope,sub_sub_sub_cancel_right,z.pair_slope];rfl) hs


theorem Alternate.points_injective (b : Fin m) : Function.Injective (points k H x b) := by
  by_contra hne
  let S := classes (points k H x b)
  let r (B : R) := (fibre (points k H x b) B).card
  let D := grouped a k H x x b
  let E := grouped a k H x y b
  let T (n : ℕ) (B : R) := Pairing.focus (r B*H+n) (D B-E B)
  let U (B : R) := (X*C (shift H)-C B)^(r B)
  have hd (B : R) : OnLayer (D B) (r B*H) (U B) :=
    grouped_layer z.toOpening z.left_mem (fun i => rfl) b B
  have he (B : R) : OnLayer (E B) (r B*H) (U B) :=
    grouped_layer z.toOpening z.right_mem z.same_gamma b B
  suffices hs : ∀ n, m*H+n ≤ w →
      (m*H+n ≠ w ∧ ∀ B ∈ S,T n B = 0) by
    have hm := z.weight_floor
    exact (hs (w-m*H) (by omega)).1 (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hδ (B) (hB : B ∈ S) : OnLayer (D B-E B) (r B*H+n) (T n B) := by
      apply OnLayer.up
      intro j hj
      by_cases h₀ : j < r B*H
      · exact ((hd B).sub (he B)).below h₀
      have hh := (ih (j-r B*H) (by omega) (by omega)).2 _ hB
      unfold T at hh
      rwa [Nat.add_sub_cancel' (le_of_not_gt h₀)] at hh
    have h₀ := on_response (r:=fun B => r B*H) (S:=S) (u:=U) (v:=T n)
      (f:=D) (g:=E) (fun B _ => hd B) (fun B _ => he B) hδ
    have hh := h₀.at_focus
    unfold D E S r at hh
    rw [grouped_prod,grouped_prod,grouped_order,← centeredDelta,z.focus b hn] at hh
    obtain ⟨hv,hv'⟩ := no_residue_scaled (H:=H) (A:=T n) (n:=r)
      (z.distinct_groups b) (fun _ h => z.group_degree b hne h _) hh.symm
    refine ⟨?_,hv'⟩
    intro e
    rw [ite_eq_left e] at hv
    exact lead_ne z.toMixed z.paired b hv

theorem Alternate.gamma_injective : Function.Injective (fun i => gamma k H (x i)) := by
  intro i j he
  apply z.points_injective i
  simp only [points,he]

theorem Alternate.contact_eq {i j : Fin m} (hne : i ≠ j) :
    contact k (x i) (x j) = H := by
  refine le_antisymm ?_ (z.least i j hne)
  by_contra! h
  exact z.gamma_injective.ne hne.symm
    (agree_sub.mp (gamma_start (x:=x i) (y:=x j) (k:=k) (z.paired.unique.ne hne.symm)).1 _ h)

theorem Alternate.weight_eq : w = k+(m-1)*H := by
  let i : Fin m := ⟨0,by have := z.three;omega⟩
  rw [← z.weights i,z.tag_diff (z.paired.mem_left i) (z.paired.mem_right i) (z.different i),
    rowSum,sum_congr rfl (g:=fun _ => H) (fun j hj => z.contact_eq (mem_erase.mp hj).1.symm)]
  simp

end StanleyM3.Cross
