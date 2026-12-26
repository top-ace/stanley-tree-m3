module
public import StanleyM3.Polygon.Regular
public import StanleyM3.Polygon.Panel

/-! Descend the circular order from a faithful rational evaluation
to the residue plane over ℚ(ξ). -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
open StanleyM3.Disjoint Polynomial
variable {a m s c k n b : ℕ} {l h u v : Multiset RTree} {q : Alpha a m s c k l h u v}
variable {X₀ Y₀ : Fin m → RTree} {S : Finset ℕ} {D : ℕ → ℕ}
variable {f g h₀ : RTree → Series} {u₀ v₀ : ℚ} {α : Type} {label : RTree → α}
variable {σ τ : Shape} {π ρ : Fin σ.size ≃ Fin m} {π' ρ' : Fin τ.size ≃ Fin m}

abbrev Coords := ℚ[X] × ℚ[X]
abbrev Base := FractionRing ℚ[X]

def embed : Coords →+ Base × Base :=
  (algebraMap ℚ[X] Base).toAddMonoidHom.prodMap (algebraMap ℚ[X] Base).toAddMonoidHom

def read (u v : ℚ) : Coords →+ V where
  toFun z := (z.1.eval u,z.2.eval u+v*z.2.eval u)
  map_zero' := by simp
  map_add' := by intro x y; ext <;> simp; ring

def double (z : Coords) : Atom := (z.1,z.2,z.2)

theorem read_double (z : Coords) (u v : ℚ) :
    readAtom u v (double z) = read u v z := rfl

theorem embed_area (x y : Coords) :
    area (embed x) (embed y) = algebraMap ℚ[X] Base (x.1*y.2-x.2*y.1) := by
  rw [map_sub,map_mul,map_mul];rfl

theorem read_area (x y : Coords) (u v : ℚ) :
    area (read u v x) (read u v y) = (1+v)*(x.1*y.2-x.2*y.1).eval u := by
  simp [read,area]
  ring

def planted (f g : RTree → Series) (X₀ : Fin m → RTree) (i : Fin m) : Coords :=
  ((f (X₀ i)).coeff 0,(g (X₀ i)).coeff 0)

/-- Residue plane in the two normalized columns, before any rational evaluation. -/
def plane (f g : RTree → Series) (X₀ : Fin m → RTree) :=
  embed ∘ planted f g X₀

theorem planted_eq (f g : RTree → Series) (X₀ : Fin m → RTree) (u v : ℚ) :
    read u v ∘ planted f g X₀ = ground (spot f g g u v ∘ X₀) := by
  funext i
  rw [ground,Function.comp_apply,Function.comp_apply,spot_coeff]
  rfl

def Verified (P : Fin m → Coords) (u v : ℚ) : Prop :=
  ∀ z ∈ testsAll P, read u v z = 0 → z=0

theorem Verified.affine {P : Fin m → Coords} (hv : Verified P u₀ v₀)
    (ha : σ.Affine (read u₀ v₀ ∘ P) π) : σ.Affine (embed ∘ P) π := by
  apply affine_of_tests
  · intro i
    rw [← error_hom,hv _ (test_mem P π i) (by rw [error_hom];exact test_eq ha i),map_zero]
  intro he
  rw [← radius_hom,← radius_hom,embed_area] at he
  have hz := IsFractionRing.injective ℚ[X] Base (he.trans (map_zero _).symm)
  have hn := test_area ha
  rw [← radius_hom,← radius_hom,read_area,hz,eval_zero,mul_zero] at hn
  exact hn rfl

theorem verified (t : Multiset RTree) (k : ℕ) (f g : RTree → Series)
    (X₀ Y₀ : Fin m → RTree) :
    ∃ u v, Accurate t k f g g u v ∧ Verified (planted f g X₀) u v ∧
      Verified (planted f g Y₀) u v := by
  let S := sample t k f g g
  let T := (S ×ˢ S).image (fun p => p.1+p.2)
  let W := testsAll (planted f g X₀) ∪ testsAll (planted f g Y₀)
  obtain ⟨u,v,hh⟩ := pick (((T ×ˢ T).image (fun p => p.1-p.2)) ∪ W.image double)
  have he (z) (hz : z ∈ W) (hn : read u v z=0) : z=0 := by
    have h := hh (double z) (mem_union_right _ (mem_image_of_mem _ hz)) hn
    exact Prod.ext (congrArg (fun x : Atom => x.1) h) (congrArg (fun x : Atom => x.2.1) h)
  refine ⟨u,v,?_,fun _ hz => he _ (mem_union_left _ hz),fun _ hz => he _ (mem_union_right _ hz)⟩
  intro A hA B hB C hC D hD h₂
  refine sub_eq_zero.mp (hh _ (mem_union_left _ ?_) ?_)
  · refine mem_image.mpr ⟨(A+B,C+D),mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_image.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,rfl⟩
    exact mem_image.mpr ⟨(C,D),mem_product.mpr ⟨hC,hD⟩,rfl⟩
  rw [Disjoint.read_sub,read_add,read_add,h₂,sub_self]

/-- Circular order and opposite sums, entirely over the original
coefficient rings. The third column can equal either of the other two. -/
structure Lifted (b : ℕ) (X₀ Y₀ : Fin m → RTree) (f g h₀ : RTree → Series)
    (σ : Shape) (π ρ : Fin σ.size ≃ Fin m) : Prop where
  left : σ.Affine (plane f g X₀) π
  right : σ.Affine (plane f g Y₀) ρ
  first : Across σ b π ρ X₀ Y₀ f
  second : Across σ b π ρ X₀ Y₀ g
  third : Across σ b π ρ X₀ Y₀ h₀

theorem directionslift_exact (p : Columns q b S D f g h₀)
    (ix : Index label l h X₀ Y₀) (hm : 4 ≤ m)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0) :
    (m = 4 ∨ m = 6) ∧ ∃ σ π ρ, Lifted b X₀ Y₀ f g h₀ σ π ρ := by
  obtain ⟨u,v,ha,hu,hv'⟩ := verified (l+h) k f g X₀ Y₀
  obtain ⟨hm',σ,π,ρ,h⟩ := directions_at p ix hm hf hg hv ha
  obtain ⟨_,hg'⟩ := h.directions
  refine ⟨hm',σ,π,ρ,hu.affine ?_,hv'.affine ?_,h.first,h.second,h.third⟩
  · rw [planted_eq]; exact hg'.left.affine
  rw [planted_eq]; exact hg'.right.affine

theorem Across.congr (hf : Across σ b π ρ X₀ Y₀ f) (hx : ∀ i, f (X₀ i) = g (X₀ i))
    (hy : ∀ i, f (Y₀ i) = g (Y₀ i)) : Across σ b π ρ X₀ Y₀ g := by
  intro i j
  simpa only [hx,hy] using hf i j

theorem plane_congr {f' g' : RTree → Series} (hf : ∀ i, f (X₀ i) = f' (X₀ i))
    (hg : ∀ i, g (X₀ i) = g' (X₀ i)) : plane f g X₀ = plane f' g' X₀ := by
  funext i
  simp only [plane,planted,Function.comp_apply,hf,hg]

theorem Lifted.congr (ix : Index label l h X₀ Y₀)
    (h₁ : Lifted b X₀ Y₀ f g h₀ σ π ρ)
    {f' g' h' : RTree → Series} (hf : ∀ x ∈ l+h, f x = f' x)
    (hg : ∀ x ∈ l+h, g x = g' x) (hh : ∀ x ∈ l+h, h₀ x = h' x) :
    Lifted b X₀ Y₀ f' g' h' σ π ρ := by
  refine ⟨?_,?_,h₁.first.congr (fun i => hf _ (ix.left_all i)) (fun i => hf _ (ix.right_all i)),
    h₁.second.congr (fun i => hg _ (ix.left_all i)) (fun i => hg _ (ix.right_all i)),
    h₁.third.congr (fun i => hh _ (ix.left_all i)) (fun i => hh _ (ix.right_all i))⟩
  · rw [← plane_congr (fun i => hf _ (ix.left_all i)) (fun i => hg _ (ix.left_all i))]
    exact h₁.left
  rw [← plane_congr (fun i => hf _ (ix.right_all i)) (fun i => hg _ (ix.right_all i))]
  exact h₁.right

end StanleyM3.Polygon
