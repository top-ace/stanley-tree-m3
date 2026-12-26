module
public import StanleyM3.Cross.Cubic

/-! Geometric profiles, the weighted jump and the paired large factors. -/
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
variable (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P)

def cutQ (x : Fin 3 → RTree) (i : Fin 3) := geom (x i).Q
def cutP (x : Fin 3 → RTree) (i : Fin 3) := geom (x i).P
def cutE (a j : ℕ) (x : Fin 3 → RTree) (i : Fin 3) := geom (slope (a-j) (x i))
def cutC (j : ℕ) (x : Fin 3 → RTree) (i : Fin 3) := geom (product (x i) j)
def gapE (a j : ℕ) (x y : Fin 3 → RTree) := cutE a j x-cutE a j y
def gapJ (J δ : ℕ) (x y : Fin 3 → RTree) (i : Fin 3) :=
  geom (underneath J δ (x i)).P-geom (underneath J δ (y i)).P
def cutB (a j r : ℕ) (x : Fin 3 → RTree) (i : Fin 3) :=
  geom (pderiv (a-r) (slope (a-j) (x i)))

theorem cutC_zero (x : Fin 3 → RTree) (j : ℕ) (i : Fin 3) : (cutC j x i).coeff 0=1 :=
  geom_zero (product_zero ..)

theorem cutP_zero (x : Fin 3 → RTree) (i : Fin 3) : (cutP x i).coeff 0=1 :=
  geom_zero (P_zero _)

theorem cutQ_zero (x : Fin 3 → RTree) (i : Fin 3) : (cutQ x i).coeff 0=1 :=
  geom_zero (((truncate_Q (x i)) _ (x i).order_pos).trans (P_zero _))

theorem cutP_bound (hx : z.order=d) : (geom z.P).natDegree≤d-1 :=
  geom_degree (hx ▸ Nat.le_sub_one_of_lt z.P_degree)

theorem cutP_hit (ho : z.order=z'.order) (hne : z≠z') :
    ∃ i,0 < i ∧ i+2≤z.order ∧ Hit i (geom z.P-geom z'.P) := by
  obtain ⟨i,hp,hb,h₀,hn,_⟩ := geometric_variation [] ho hne
  rw [← map_sub]
  exact ⟨i,hp,hb,X_pow_dvd_iff.mpr fun j hj => by rw [geom_coeff];exact (h₀ _ hj).1,
    by rw [geom_coeff];exact hn⟩

theorem cutE_bound (hx : z.order=a) (j : ℕ) :
    (geom (slope (a-j) z)).natDegree≤j :=
  geom_degree ((slope_bound hx _).trans (by omega))

theorem single_product (hx : univ.val.map x=l) (a j : ℕ) :
    geom (pderiv (a-j) (forest l)) = singleRow (cutE a j x) (cutQ x) := by
  rw [← hx,forest_list,pderiv_three,geom_single];rfl

theorem mixed_product (hx : univ.val.map x=l) (a j r : ℕ) :
    geom (pderiv (a-r) (pderiv (a-j) (forest l))) =
      singleRow (cutB a j r x) (cutQ x) + mixedRow (cutE a j x) (cutE a r x) (cutQ x) := by
  rw [← hx,forest_list,pderiv_three,pderiv_single,map_add,geom_single,geom_mixed];rfl

theorem head_product (hx : univ.val.map x=l) (ho : ∀ i,(x i).order=a)
    (j : ℕ) :
    geom (pderiv a (pderiv (a-j) (forest l))) = pairRow (cutE a j x) (cutQ x) := by
  have he : cutB a j 0 x=0 := by
    funext i
    rw [cutB,Nat.sub_zero,slope,MvPolynomial.pderiv_comm,top_deriv (ho i),
      MvPolynomial.pderiv_one,map_zero]
    rfl
  have hh : cutE a 0 x=1 := by
    funext i
    rw [cutE,Nat.sub_zero,slope,top_deriv (ho i),map_one]
    rfl
  simpa only [he,hh,singleRow,triple,Pi.zero_apply,zero_mul,zero_add,Nat.sub_zero,pairRow] using
    mixed_product hx a j 0

end StanleyM3.Cross
