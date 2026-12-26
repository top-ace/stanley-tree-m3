module
public import StanleyM3.Disjoint.Panel

/-! The first varying coefficient of the new mark is the coefficient
of the new type up to a common translation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ}
variable {P Q : Fin m → Fin m}

abbrev newColumn (r : Record q) (e σ : ℕ) (x : RTree) := skipCost σ (r.B e x)
abbrev oldColumn (r : Record q) (x : RTree) := skipCost r.geo (r.slope x)

structure Width (r : Record q) (e σ : ℕ) (X₀ : Fin m → RTree) : Prop where
  pos : 0 < σ
  bound : σ+2 ≤ e
  same : ∀ x ∈ l+h, ∀ y ∈ l+h, Close σ (r.corrected e x) (r.corrected e y)
  hit : ∃ i j, (names r e X₀ i).coeff σ ≠ (names r e X₀ j).coeff σ

theorem old_head (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (oldColumn r y).coeff 0 - (oldColumn r x).coeff 0 = r.γ y-r.γ x := by
  rw [oldColumn,oldColumn,skipCost_coeff,skipCost_coeff,add_zero,← coeff_sub,
    (r.slope_difference tr hy hx).coeff r.geo_lt,coeff_sub]
  exact r.leading tr.prior hy hx

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem represented (hx : x ∈ l+h) :
    ∃ i, r.corrected e x = names r e X₀ i := by
  rcases Multiset.mem_add.mp hx with h|h
  · obtain ⟨i,rfl⟩ := cover_list g.left h
    exact ⟨_,rfl⟩
  obtain ⟨i,rfl⟩ := cover_list g.right h
  exact ⟨_,g.rightName i⟩

theorem width : ∃ σ, Width r e σ X₀ := by
  obtain ⟨i,j,hij⟩ : ∃ i j : Fin m, i ≠ j := by
    have := q.three
    exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩
  have ht : ∃ n, ∃ u v, (names r e X₀ u).coeff n ≠ (names r e X₀ v).coeff n := by
    by_contra! he
    exact g.injective.ne hij (by ext n : 2; exact he n _ _)
  let σ := Nat.find ht
  obtain ⟨u,v,huv⟩ := Nat.find_spec ht
  have hn : names r e X₀ u ≠ names r e X₀ v := fun h => huv (by rw [h])
  have hs : ∀ i j, Close σ (names r e X₀ i) (names r e X₀ j) :=
    fun i j => Close.of_coeff fun n hn =>
      by_contra (fun h => Nat.find_min ht hn ⟨i,j,h⟩)
  have he : reach (names r e X₀) u v = σ :=
    order_at (hs u v) (by rw [coeff_sub];exact sub_ne_zero.mpr huv)
  have hh := g.short u v (fun he => hn (by rw [he]))
  rw [he] at hh
  refine ⟨σ,hh.1,hh.2,?_,u,v,huv⟩
  intro x hx y hy
  obtain ⟨i,hx'⟩ := g.represented hx
  obtain ⟨j,hy'⟩ := g.represented hy
  rw [hx',hy'];exact hs i j

theorem B_close (hσ : Width r e σ X₀) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close σ (r.B e x) (r.B e y) := by
  have he := B_difference g.trail g.cost g.next.bounded hy hx
  exact (he.mono (by have := hσ.bound;omega)).dvd
    (dvd_mul_of_dvd_right (hσ.same _ hx _ hy) _)

theorem B_coefficient (hσ : Width r e σ X₀) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (newColumn r e σ x).coeff 0 - (newColumn r e σ y).coeff 0 =
      (r.corrected e x).coeff σ - (r.corrected e y).coeff σ := by
  have he := B_difference g.trail g.cost g.next.bounded hy hx
  rw [newColumn,newColumn,skipCost_coeff,skipCost_coeff,add_zero,← coeff_sub,
    he.coeff (by have := hσ.bound;omega),left_edge _ _ (hσ.same _ hx _ hy),
    Record.L,path_zero,one_mul,coeff_sub]

theorem new_paired (hσ : Width r e σ X₀) (i : Fin m) :
    (newColumn r e σ (X₀ i)).coeff 0 = (newColumn r e σ (Y₀ i)).coeff 0 := by
  rw [← sub_eq_zero,g.B_coefficient hσ (g.left_all i) (g.right_all i),g.rightName,sub_self]

theorem new_varies (hσ : Width r e σ X₀) :
    ∃ i j, (newColumn r e σ (X₀ i)).coeff 0 ≠ (newColumn r e σ (X₀ j)).coeff 0 := by
  obtain ⟨i,j,hij⟩ := hσ.hit
  refine ⟨i,j,fun h => hij (sub_eq_zero.mp ?_)⟩
  rw [names,names,← g.B_coefficient hσ (g.left_all i) (g.left_all j),h,sub_self]

end Duo
end StanleyM3.Disjoint
