module
public import StanleyM3.Cross.PriorPath

/-! The varying segment factors out of the geometric upper profile. The common remainder starts at the segment order. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}

theorem plug_rest (T : List RTree) (ho : ∀ i,(U i).order=D) :
    ∃ B : Series,X^D ∣ B ∧ ∀ i,
      geom (plug T (U i)).Q=geom (off T)*cutP U i+B := by
  refine ⟨geom (plug T (U 0)).Q-geom (off T)*cutP U 0,?_,?_⟩
  · have he := geom_close (((truncate_Q (plug T (U 0))).mono (by
      rw [order_plug];exact Nat.le_add_left ..)).trans (truncate_path T (U 0)))
    rw [ho,map_mul] at he
    exact he
  intro i
  have hv := geom_plug T ((ho i).trans (ho 0).symm)
  rw [cutP,cutP]
  linear_combination hv

theorem upper_block (T : List RTree) (ho : ∀ i,(U i).order=D)
    (L : List RTree) :
    ∃ A B : Series,A.coeff 0=1 ∧ X^D ∣ B ∧ ∀ i,
      geom (upperPath ((T++[U i])++L)).Q=geom (off T)*cutP U i*A+B := by
  by_cases h : L=[]
  · subst L
    obtain ⟨B,hb,he⟩ := plug_rest T ho
    refine ⟨1,B,by simp,hb,?_⟩
    intro i;rw [List.append_nil,upper_snoc,mul_one,he]
  let z := upperPath L
  let W := fun i => link (U i) z
  have hv (i : Fin 3) : (W i).order=D+z.order := by rw [show W i=link (U i) z from rfl,
    order_link,ho]
  obtain ⟨B,hb,he⟩ := plug_rest T hv
  refine ⟨geom z.Q,B,geom_zero (((truncate_Q z) _ z.order_pos).trans (P_zero _)),
    mono_dvd hb (Nat.le_add_right ..),?_⟩
  intro i
  rw [append_top h,plug_append]
  change geom (plug T (W i)).Q=_
  rw [he,cutP,show W i=link (U i) z from rfl,P_link,map_mul,mul_assoc]
  rfl

theorem upper_between (hf : Present z j) (hv : Present (lower z j) r)
    (hh : 2*(j+r)≤z.order) :
    upper z (j+r)=upperPath (route z j++route (lower z j) r) := by
  rw [upper,extend_route hh hf hv]

theorem link_lower_order (hx : ∀ i,(x i).order=a) (hp : ∀ i,Present (x i) j) :
    ∀ i,(cutAt x j i).order=a-j := fun i => sub_order (hp i) (hx i)

end StanleyM3.Cross
