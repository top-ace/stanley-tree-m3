module
public import StanleyM3.Many.Immediate
public import StanleyM3.Cross.Geometric
public import StanleyM3.Disjoint.Host
public import StanleyM3.Disjoint.Specialize

/-! Specializing the geometric parameter to a rational point while
retaining the distinctions among finitely many equal-order pairs. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows
open Polynomial Finset RTree M3 StanleyM3.Path Many
open StanleyM3.Disjoint (Series geom geom_sub geom_plug geom_zero geom_layer geom_close markAt)
open Cross (Mismatch underneath orders)
open scoped Classical
variable {a m s c k w H d e δ n : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {ξ : ℚ}
variable {i j : Fin m}

def atXi (ξ : ℚ) : Series →+* T := mapRingHom (evalRingHom ξ)

theorem atXi_coeff (ξ : ℚ) (F : Series) (n : ℕ) :
    (atXi ξ F).coeff n = (F.coeff n).eval ξ := coeff_map _ _

theorem atXi_C (ξ : ℚ) (F : T) :
    atXi ξ (C F) = C (F.eval ξ) := Polynomial.map_C _

theorem atXi_X (ξ : ℚ) : atXi ξ X = X := Polynomial.map_X _

theorem atXi_geom (ξ : ℚ) (F : R) :
    atXi ξ (geom F) = readAt (fun _ => ξ) F := by
  ext n
  rw [atXi_coeff,Disjoint.geom_coeff,readAt_coeff]
  have he : (evalRingHom ξ).comp HFT.High.barR = MvPolynomial.eval (fun _ => ξ) := by
    ext i
    · simp [HFT.High.barR]
    change eval ξ (HFT.High.barR (p i)) = _
    rw [HFT.High.bar_p,eval_X,MvPolynomial.eval_X]
  exact DFunLike.congr_fun he _

theorem read_sub {z t : RTree} (ho : z.order=t.order) (ξ : ℚ) :
    readAt (fun _ => ξ) z.Q-readAt (fun _ => ξ) t.Q =
      readAt (fun _ => ξ) z.P-readAt (fun _ => ξ) t.P := by
  simpa only [map_sub,atXi_geom] using congrArg (atXi ξ) (geom_sub ho)

theorem eval_sub {z t : RTree} (ho : z.order=t.order) (ξ : ℚ) :
    (readAt (fun _ => ξ) z.P-readAt (fun _ => ξ) t.P).eval 1 = 0 := by
  have he := congrArg (evalRingHom ξ) (Disjoint.Conv.eval_equal ho)
  rw [← atXi_geom,← atXi_geom,← map_sub]
  rw [← eval_map_apply,map_one,map_zero] at he
  exact he

theorem pick_pairs (S : Finset (RTree × RTree)) :
    ∃ ξ : ℚ, ∀ p ∈ S, p.1.order=p.2.order → p.1≠p.2 →
      readAt (fun _ => ξ) p.1.P ≠ readAt (fun _ => ξ) p.2.P := by
  let D (p : RTree × RTree) := geom p.1.P-geom p.2.P
  let f (p) := (D p).coeff (D p).natTrailingDegree
  obtain ⟨ξ,hξ⟩ := Disjoint.avoid_poly (S.image f)
  refine ⟨ξ,fun p hp ho hn => ?_⟩
  obtain ⟨_,_,_,hh⟩ := Cross.cutP_hit ho hn
  have ha : f p ≠ 0 := (Cross.hit_exists hh.ne).2
  intro he
  apply hξ _ (mem_image_of_mem f hp) ha
  unfold f
  rw [← atXi_coeff]
  unfold D
  rw [map_sub,atXi_geom,atXi_geom,he,sub_self,coeff_zero]

end StanleyM3.GeoRows
