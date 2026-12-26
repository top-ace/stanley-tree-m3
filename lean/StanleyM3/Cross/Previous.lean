module
public import StanleyM3.Cross.Proceed

/-! The previous reciprocal test vanishes identically because the remaining product is too short. -/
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
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (p₀ : Probe a s c k w H (K+A₀) D (H-g) δ σ l h u v x y U (join x K T))
variable (r₀ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T
  (gapE a (K+A₀+δ) x y))

include p₀ r₀

theorem Probe.previous_identity :
    singleRow (gapE a (K+A₀+δ) x y) (cutC K x) =
      cutC K x 0*cutC K x 1*cutC K x 2 *
        (geom (off T)*dot3 (cutP U) (gapJ (K+A₀) δ x y)) := by
  let Z := fun i => geom (off T)*(cutP U i*gapJ (K+A₀) δ x y i)
  have hv : gapE a (K+A₀+δ) x y=(fun i => cutC K x i*Z i) := by
    funext i
    rw [p₀.leading_jump p₀.delayed,r₀.current]
    unfold Z
    ring
  rw [hv,reciprocal_sum,dot3]
  congr 1
  rw [mul_sum]

theorem Probe.short_product : dot3 (cutP U) (gapJ (K+A₀) δ x y)=0 := by
  have he := r₀.prev_reciprocal
  rw [p₀.previous_identity r₀] at he
  have h₁ : (cutC K x 0*cutC K x 1*cutC K x 2).coeff 0=1 := by
    rw [Obstruction.mul_0,Obstruction.mul_0,cutC_zero,cutC_zero,cutC_zero,one_mul,one_mul]
  have h₂ := unit_cancel (geom_zero (off_zero T)) (unit_cancel h₁ he)
  have hv := degree_sum (G:=cutP U) (fun i => cutP_bound (r₀.size_new i)) p₀.gap_degree
  exact low_degree h₂ (hv.trans_lt (by have := p₀.distance_room r₀;omega))

theorem Probe.previous_hit :
    Hit (σ+(V+V₀)) (dot3 (gapE a (K+A₀+δ) x y) (cutC K x)) := by
  apply r₀.old.reverse p₀ (Nat.le_add_right ..)
  rw [p₀.previous_identity r₀,p₀.short_product r₀,mul_zero,mul_zero]
  exact dvd_zero _

theorem Probe.no_first_step (he : K=k) : False := by
  subst K
  obtain ⟨hh,hv⟩ := p₀.theta r₀.old (p₀.previous_hit r₀)
  let m := V+V₀-k
  have hm : m<V := by have := r₀.old.beta_lt;unfold m;omega
  have hA := r₀.dist
  have hk := r₀.short.trans r₀.reduced
  have hd := r₀.next_half
  have hσ := p₀.stop.trans p₀.short_delta
  have hq : ∀ i,σ+(k+m)<orders x y i :=
    fun i => lt_trans (by have := r₀.old.alpha_lt;omega) (p₀.late_diag p₀.delayed i)
  have hr : RootRun a s c k w H m l h u v x y := by
    exact ⟨p₀.toOpening,by omega,by omega,
      fun z hz z' hz' => (r₀.change.prior z hz z' hz').mono (by omega),
      fun i => by have := hq i;omega⟩
  exact p₀.root_clash hr hv hq

end StanleyM3.Cross
