module
public import StanleyM3.Shared.FirstBundle

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem First.product (w : First g φ n) :
    X^n ∣ grid φ g.beta l h ∧
    (grid φ g.beta l h).coeff n =
    ∑ b ∈ g.colors φ, along b (g.row φ n b) *
      ∏ c ∈ (g.colors φ).erase b, line c ^ g.count φ c := by
  let A := atom φ
  let P := fun b => (bundle A (g.partL φ b)).map (along b)
  let Q := fun b => (bundle A (g.partR φ b)).map (along b)
  let B := fun b => line b ^ g.count φ b
  have hp (b) (_ : b ∈ g.colors φ) : (P b).coeff 0 = B b := by
    rw [show P b = _ from rfl,coeff_map,bundle_zero,map_pow,along_X];rfl
  have hq (b) (_ : b ∈ g.colors φ) : (Q b).coeff 0 = B b := by
    rw [show Q b = _ from rfl,coeff_map,bundle_zero,← g.size_eq,map_pow,along_X];rfl
  have he (b) : P b-Q b = (g.change φ b).map (along b) := (Polynomial.map_sub ..).symm
  have hv (b) (hb : b ∈ g.colors φ) : X^n ∣ P b-Q b := by
    rw [he]
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_map,X_pow_dvd_iff.mp (w.low b hb) i hi,map_zero]
  have h₁ : sheet A (φ ∘ g.beta) l = ∏ b ∈ g.colors φ, P b :=
    sheet_groups _ (fun _ hx => g.color_left φ hx)
  have h₂ : sheet A (φ ∘ g.beta) h = ∏ b ∈ g.colors φ, Q b :=
    sheet_groups _ (fun _ hx => g.color_right φ hx)
  unfold grid
  rw [h₁,h₂]
  obtain ⟨hs,ht⟩ := prod_front hp hq hv
  refine ⟨hs,ht.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
  rw [he,coeff_map];rfl

theorem Collision.few (w : Collision g φ z) : (g.colors φ).card < m := by
  have hne : ¬ (l.map (φ ∘ g.beta)).Nodup := by
    obtain ⟨x,hx,y,hy,hn,he⟩ := w.repeat_label
    exact fun h => hn (Multiset.inj_on_of_nodup_map h _ hx _ hy he)
  have hm := Multiset.toFinset_card_le (m:=l.map (φ ∘ g.beta))
  unfold Data.colors nodes
  refine lt_of_lt_of_eq ?_ ((Multiset.card_map (φ ∘ g.beta) l).trans g.lenL)
  exact lt_of_le_of_ne hm (fun e => hne (Multiset.toFinset_card_eq_card_iff_nodup.mp e))

theorem Collision.many (w : Collision g φ z) : 2 ≤ (g.colors φ).card := by
  by_contra! hn
  have h := Finset.card_le_one.mp (show (g.colors φ).card ≤ 1 by omega)
  exact w.varies (fun x hx y hy => h _ (g.color_left φ hx) _ (g.color_left φ hy))

end StanleyM3.Shared
