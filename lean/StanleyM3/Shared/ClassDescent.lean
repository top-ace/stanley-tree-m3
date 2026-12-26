module
public import StanleyM3.Shared.PencilTest

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma)
open scoped Classical
variable {K : Type} [Field K] (φ : Z →+* K) {f : RTree → Z} {G₀ : Z}

theorem omitted_shift (l : Multiset RTree) (b : Z) (x : RTree) :
    omitted φ (fun z => f z - b) l (φ (f x-b)) = omitted φ f l (φ (f x)) := by
  apply filter_eq
  intro z _
  simp only [map_sub,ne_eq,sub_left_inj]

/-- No Hensel lifting is needed. At the exact root for the second class
the factors in the other classes are units. This turns a repeated first
class into a strictly smaller complement for the second one. -/
theorem class_descent (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, θ k x - θ k y = G₀ * (f x-f y))
    (hm : l.map f = h.map f) (hv : φ (differenceZ l h) ≠ 0)
    (hx : x ∈ l) (hy : y ∈ l) (hne : φ (f x) ≠ φ (f y))
    (hd : (omitted φ f l (φ (f y))).card ≤ m-2) :
    (omitted φ f l (φ (f x))).card < (omitted φ f l (φ (f y))).card := by
  have he : φ (f x-f y) ≠ 0 := by rw [map_sub];exact sub_ne_zero.mpr hne
  have h₁ := pencil_bound (f:=f) φ l (f y)
  have h₂ := pencil_bound (f:=f) φ h (f y)
  rw [← omitted_card φ hm] at h₂
  have ht := residual_test φ g hg (f:=fun z => f z-f y) (y:=y)
    (fun z hz => hc z hz y (by simp [hy])) h₁ h₂ hd hx he
  have e := trade_degree φ (f:=fun z => f z-f y) g hx he hv ht
  rw [omitted_shift,← omitted_card φ hm] at e
  by_contra! bad
  have := Nat.mul_le_mul_left k bad
  omega

theorem complement_size (l : Multiset RTree) (f : RTree → Z) (b : K) :
    (omitted φ f l b).card + (l.map (φ ∘ f)).count b = l.card := by
  rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  have h' := congrArg Multiset.card (Multiset.filter_add_not (fun x => φ (f x) ≠ b) l)
  rw [Multiset.card_add] at h'
  refine Eq.trans ?_ h'
  congr 2
  apply filter_eq
  intro z _
  simp [eq_comm]

theorem distinct_mod (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, θ k x - θ k y = G₀ * (f x-f y))
    (hm : l.map f = h.map f) (hv : φ (differenceZ l h) ≠ 0)
    (hvar : ¬ Common l (fun x => φ (f x))) :
    (l.map (φ ∘ f)).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro b
  by_contra! bad
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp
    (show 0 < (l.map (φ ∘ f)).count b by omega))
  have hs := complement_size φ l f (φ (f y))
  change 1 < (l.map (φ ∘ f)).count (φ (f y)) at bad
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ l, φ (f x) ≠ φ (f y) := by
    by_contra! hh
    exact hvar (fun a ha b hb => (hh a ha).trans (hh b hb).symm)
  have hcard := g.lenL
  have ht := class_descent φ g hg hc hm hv hx hy hne (by omega)
  exact ht.not_ge (class_descent φ g hg hc hm hv hy hx (Ne.symm hne) (by omega)).le

end StanleyM3.Shared
