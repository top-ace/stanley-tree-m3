module
public import StanleyM3.Three.Cubic

/-! Propagate a linear constraint on coefficient vectors through
fixed factors and through products in which at most one factor can
vary at each weight. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {D : Deck 3 l h} {W : Space} {f g : RTree → R}

def Held (D : Deck 3 l h) (W : Space) (n : ℕ) (f : RTree → R) : Prop :=
  ∀ i < n, D.level f i ∈ W

def Same (l h : Multiset RTree) (n : ℕ) (f : RTree → R) :=
  ∀ x ∈ l+h, ∀ y ∈ l+h, Agree n (f x) (f y)

theorem Same.scalar (hc : Same l h n f) (D : Deck 3 l h) (hi : i < n) :
    ∃ c : Fr, D.level f i = c • (1:V) :=
  D.col_common (fun x hx y hy => hc x hx y hy i hi)

theorem Same.held (hc : Same l h n f) (D : Deck 3 l h) (h₁ : (1:V) ∈ W) : Held D W n f := by
  intro i hi
  obtain ⟨c,hc⟩ := hc.scalar D hi
  rw [hc]
  exact W.smul_mem _ h₁

theorem linear_common (D : Deck 3 l h) (h₁ : (1:V) ∈ W) (hc : Common (l+h) f) :
    D.col f ∈ W := by
  obtain ⟨c,he⟩ := D.col_common hc
  rw [he]
  exact W.smul_mem c h₁

theorem linear_shift (D : Deck 3 l h) (h₁ : (1:V) ∈ W)
    (he : ∀ x ∈ l+h, ∀ y ∈ l+h, f x - f y = g x - g y)
    (hg : D.col g ∈ W) : D.col f ∈ W := by
  have hc : Common (l+h) (fun z => f z - g z) := by
    intro x hx y hy
    linear_combination he x hx y hy
  have hh := linear_common D h₁ hc
  rw [show D.col (fun z => f z - g z) = D.col f - D.col g from map_sub D.col f g] at hh
  exact (W.sub_mem_iff_left hg).mp hh

theorem space_common (D : Deck 3 l h) (h₁ : (1:V) ∈ W) (hc : Common (l+h) f) :
    D.InSpace W f :=
  fun _ => linear_common D h₁ (fun _ hx _ hy => congrArg (layer · _) (hc _ hx _ hy))

theorem space_layer (D : Deck 3 l h) (hc : ∀ x ∈ l+h, Pure n (f x))
    (hf : D.col f ∈ W) : D.InSpace W f := by
  intro i
  by_cases he : i = n
  · rw [he,D.level_top (f := f) (g := f) (fun _ hx => weight_pure (hc _ hx))]
    exact hf
  have hh : D.level f i = 0 := by
    funext z
    rw [Deck.level,Deck.col_apply,layer_pure_zero (hc _ (D.mem z)) he,map_zero]
    rfl
  rw [hh];exact W.zero_mem

namespace Held

theorem mono (hh : Held D W n f) (hi : i ≤ n) : Held D W i f :=
  fun j hj => hh j (hj.trans_le hi)

theorem congr (hh : Held D W n f) (he : ∀ z ∈ l+h, Agree n (f z) (g z)) :
    Held D W n g := fun _ hi => by rw [← D.level_congr he hi];exact hh _ hi

theorem fixed (hh : Held D W n f) (A : R) : Held D W n (fun z => A*f z) := by
  intro i hi
  rw [D.level_scalar]
  apply Submodule.sum_mem
  rintro ⟨d,r⟩ hd
  have : d+r=i := mem_antidiagonal.mp hd
  exact W.smul_mem _ (hh r (by omega))

theorem add (hf : Held D W n f) (hg : Held D W n g) : Held D W n (fun z => f z+g z) := by
  intro i hi
  rw [D.level_add]
  exact W.add_mem (hf i hi) (hg i hi)

theorem sub (hf : Held D W n f) (hg : Held D W n g) : Held D W n (fun z => f z-g z) := by
  intro i hi
  rw [D.level_sub]
  exact W.sub_mem (hf i hi) (hg i hi)

theorem mul (hf : Held D W n f) (hg : Held D W n g)
    (hu : Same l h i f) (hv : Same l h j g) (hn : n ≤ i+j) :
    Held D W n (fun z => f z*g z) := by
  intro r hr
  rw [D.level_mul]
  apply Submodule.sum_mem
  rintro ⟨s,t⟩ hs
  have hst : s+t=r := mem_antidiagonal.mp hs
  by_cases he : s < i
  · obtain ⟨c,hc⟩ := hu.scalar D he
    rw [hc,smul_mul_assoc,one_mul]
    exact W.smul_mem _ (hg t (by omega))
  obtain ⟨c,hc⟩ := hv.scalar D (i := t) (by omega)
  rw [hc,mul_smul_comm,mul_one]
  exact W.smul_mem _ (hf s (by omega))

end Held
end StanleyM3.Three

