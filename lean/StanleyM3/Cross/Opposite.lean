module
public import StanleyM3.Cross.SliceValue

/-! At the first differing layer the inverse and direct profiles have opposite differences. -/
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
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)
variable (hf : First3 σ F) (ht : X^(σ+2*k) ∣ ∑ i,F i)
variable (hm : Hit (σ+(V₁+R₁)) (dot3 F (cutC (K+A₀) x)))

theorem opposite_change (hy : Flat V Y) (hz : Flat V Z) (hh : Flat k (Y*Z))
    (hk : V<k) (ha : ∀ i,(Y i).coeff 0=1) (hb : ∀ i,(Z i).coeff 0=1) (i j : Fin 3) :
    (Y i).coeff V + (Z i).coeff V = (Y j).coeff V + (Z j).coeff V := by
  have he := sub_eq_zero.mpr (hh.coeff hk i j)
  rw [Pi.mul_apply,Pi.mul_apply,← coeff_sub,
    show Y i*Z i-Y j*Z j=(Y i-Y j)*Z i+(Z i-Z j)*Y j by ring,coeff_add,
    Disjoint.edge _ _ (hy i j),Disjoint.edge _ _ (hz i j),hb,ha,coeff_sub,coeff_sub] at he
  linear_combination he

theorem high_sum_pair (ht : X^n ∣ ∑ i,F i)
    (h : ∀ i,Y i+Z i=Y 0+Z 0) : Close n (dot3 F Y) (-dot3 F Z) := by
  rw [Close,sub_neg_eq_add,← dot_add,show Y+Z=copyS (Y 0+Z 0) from funext h,dot_copy]
  exact dvd_mul_of_dvd_left ht _

theorem common_neg (hc : Close n A (-B)) : Close n B (-A) := by
  rw [Close,sub_neg_eq_add] at hc ⊢
  rw [add_comm];exact hc

theorem neg_transfer (hc : Close n A (-B)) (hd : Close n A (-C')) : Close n B C' := by
  have hv := hc.symm.trans hd
  rw [Close,neg_sub_neg] at hv
  exact Close.symm hv

theorem known_zero (f : Record a 3 s c k w H K d₀ h₀ l h u v x y W₀ P₀) :
    Known l h K 0 := by
  intro z hz z' hz'
  refine ⟨(f.below_order hz).trans (f.below_order hz').symm,?_,?_⟩
  · intro j hj;rw [show j=0 by omega];exact iff_of_true (present_zero _) (present_zero _)
  intro j hj hp;omega

include f ht

theorem SpanPair.inverse_cell (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    Close (σ+(V₁+R₁)+1)
      (dot3 F (cell (cutP (cutAt (cutAt x K) b)) V))
      (-dot3 F (cell (cutC K x) V)) := by
  have hr := f.young.beta_lt
  have hu := f.young.order
  apply high_sum_pair (mono_dvd ht (by omega))
  intro i
  have he := opposite_change (Y:=cutC K x) f.old.trunks (f.before_lower hb hp)
    (f.before_flat hb hp) f.old.alpha_lt (cutC_zero x K) (cutP_zero _) i 0
  rw [cell,cell,cell,cell,← add_mul,← add_mul,← map_add,← map_add]
  rw [add_comm,he,add_comm]

end StanleyM3.Cross
