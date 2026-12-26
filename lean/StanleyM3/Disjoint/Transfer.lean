module
public import StanleyM3.Disjoint.Specialize

/-! Transport joint moments to a rational plane and to projections
whose coefficients are themselves polynomials in two variables. -/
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
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ} {f g h₀ : RTree → Series} {u₀ v₀ : ℚ}
open Pairing (bracket)
variable {K K' : Type} [CommRing K] [CommRing K'] {ι : Type}
variable {T : Finset ι} {t₀ : Multiset RTree} {A F : RTree → K} {B : ι → RTree → K}

theorem Generated.map (hh : Generated t₀ A T B F) (π : K →+* K') :
    Generated t₀ (fun x => π (A x)) T (fun i x => π (B i x)) (fun x => π (F x)) := by
  induction hh with
  | base => exact Generated.base
  | one => simp only [map_one];exact Generated.one
  | slope i hi => exact Generated.slope i hi
  | add _ _ hx hy => simpa only [map_add] using hx.add hy
  | scale c _ ih => simpa only [map_mul] using Generated.scale (π c) ih
  | congr _ he ih => exact ih.congr fun _ hx => congrArg π (he _ hx)

section
variable {a : RTree → ℚ[X]} {M : ι → RTree → ℚ[X]} {Z : RTree → Plot.Path2}
variable (hL : univ.val.map X₀=l) (hR : univ.val.map Y₀=h)
variable (hh : Joint l h N m a T M) (hf : Generated (l+h) a T M (fun x => (Z x).1))
variable (hg : Generated (l+h) a T M (fun x => (Z x).2))
include hL hR hh hf hg

theorem energy : Plot.Energy N (Z ∘ X₀) (Z ∘ Y₀) := by
  intro L j hj
  have hx := hf.map (mapRingHom (C : ℚ →+* ℚ[X]))
  have hy := hg.map (mapRingHom (C : ℚ →+* ℚ[X]))
  have hgen := ((Generated.scale L.1 hx).add
    (Generated.scale L.2.1 hy)).add (Generated.const L.2.2)
  have hv := (hh.map (C : ℚ →+* ℚ[X])).power hgen hj
  rw [bracket,listed_sum hL,listed_sum hR] at hv
  exact hv

theorem trials : Plot.Trials N (Z ∘ X₀) (Z ∘ Y₀) := by
  intro s hs
  let L (F : Plot.Form) (x : RTree) :=
    C F.dir.1 * (Z x).2 - C F.dir.2 * (Z x).1 + C F.offset
  have hgen (f) (hw : f ∈ s.map L) : Generated (l+h) a T M f := by
    obtain ⟨F,_,rfl⟩ := List.mem_map.mp hw
    exact ((Generated.scale _ hg).sub (Generated.scale _ hf)).add (Generated.const _)
  have hv := Ideal.mem_span_singleton.mp (hh.moment.list _ hgen (by simpa using hs))
  rw [bracket,listed_sum hL,listed_sum hR] at hv
  simp only [List.map_map,Function.comp_def] at hv
  exact hv
end

theorem tests {a : RTree → Series} {M : ι → RTree → Series}
    (hL : univ.val.map X₀=l) (hR : univ.val.map Y₀=h)
    (hh : Joint l h N m a T M) (hf : Generated (l+h) a T M f)
    (hg : Generated (l+h) a T M g) (he : Generated (l+h) a T M h₀) (u v : ℚ) :
    Plot.Energy N (spot f g h₀ u v ∘ X₀) (spot f g h₀ u v ∘ Y₀) ∧
    Plot.Trials N (spot f g h₀ u v ∘ X₀) (spot f g h₀ u v ∘ Y₀) := by
  let π := mapRingHom (evalRingHom u)
  have hq := hh.map (evalRingHom u)
  have hx := hf.map π
  have hy := (hg.map π).add (Generated.scale (C v) (he.map π))
  exact ⟨energy hL hR hq hx hy,trials hL hR hq hx hy⟩

end StanleyM3.Disjoint
