module
public import StanleyM3.Disjoint.Orient

/-! Opposite indices in the original new-type matching. Equality
through the first e layers of the B-coordinate identifies the same
opposite on the two lists. -/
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
variable {I J : Fin m}

theorem Close.rest {U V : Series} (h : Close n (F+U) (G+V)) (hc : Close n F G) :
    Close n U V := by
  have hh := h.sub hc
  simpa only [add_sub_cancel_left] using hh

def Cancel (n : ℕ) (X₀ Y₀ : Fin m → RTree) (I J : Fin m) (F : RTree → Series) :=
  Close n (F (Y₀ I)-F (X₀ I)) (F (X₀ J)-F (Y₀ J))

theorem Twin.cancel {F : RTree → Series} (h : Twin n X₀ Y₀ P P F) (I : Fin m) :
    Cancel n X₀ Y₀ I (P I) F := by
  rw [Cancel,Close,show ∀ a b c d : Series, (a-b)-(c-d)=(a+d)-(b+c) from fun _ _ _ _ => by ring]
  exact (h I I).symm

theorem Cancel.leading (tr : Trail q false r) (ix : Index (r.new e) l h X₀ Y₀)
    (hc : Cancel n X₀ Y₀ I J r.slope) (hn : r.geo < n) :
    r.γ (Y₀ I)-r.γ (X₀ I) = r.γ (X₀ J)-r.γ (Y₀ J) := by
  have ha := Close.coeff hc hn
  rw [coeff_sub,coeff_sub] at ha
  rw [← old_head tr (ix.left_all I) (ix.right_all I),← old_head tr (ix.right_all J) (ix.left_all J)]
  simpa only [oldColumn,skipCost_coeff,add_zero] using ha

structure Mirror (r t : Record q) (e σ : ℕ)
    (X₀ Y₀ : Fin m → RTree) (I J : Fin m) : Prop where
  width : Width r e σ X₀
  diff : (names r e X₀ I).coeff σ ≠ (names r e X₀ J).coeff σ
  B : Cancel (σ+(t.geo+1)) X₀ Y₀ I J (r.B e)
  E : Cancel (r.geo+(t.geo+1)) X₀ Y₀ I J r.slope
  old : t.γ (Y₀ I)-t.γ (X₀ I) = t.γ (X₀ J)-t.γ (Y₀ J)

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem distinguish (hij : Close e (r.B e (X₀ I)) (r.B e (X₀ J))) : I=J := by
  have hv := B_difference g.trail g.cost g.next.bounded (g.left_all J) (g.left_all I)
  have hh : Close e (r.corrected e (X₀ I)) (r.corrected e (X₀ J)) := by
    apply Close.cancel (A := r.L (X₀ J)) _ (by rw [Record.L,path_zero];exact one_ne_zero)
    rw [Close,← mul_sub]
    exact hv.symm.dvd hij
  by_contra hn
  have hs := g.bound I J
  exact trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr (g.injective.ne hn))
    (X_pow_dvd_iff.mp hh _ hs)

theorem same_opposite (h : Twin n X₀ Y₀ P Q (r.B e)) (hn : e ≤ n) : P=Q := by
  have he (i) : Close e (r.B e (Y₀ i)) (r.B e (X₀ i)) :=
    ((g.touch i).B_close g.trail g.cost (g.rightName i)).mono (g.next.bounded.trans (g.touch i).low)
  funext i
  exact g.distinguish (((h i i).mono hn).rest (he i).symm |>.trans (he (Q i)))

theorem off_center (hσ : Width r e σ X₀) (h : Twin n X₀ Y₀ P P (newColumn r e σ)) (hn : 0<n) :
    ∃ i, (names r e X₀ i).coeff σ ≠ (names r e X₀ (P i)).coeff σ := by
  obtain ⟨i,j,hij⟩ := g.new_varies hσ
  by_contra! hh
  have hv (i) : (newColumn r e σ (X₀ i)).coeff 0 = (newColumn r e σ (X₀ (P i))).coeff 0 := by
    rw [← sub_eq_zero,g.B_coefficient hσ (g.left_all _) (g.left_all _)]
    exact sub_eq_zero.mpr (hh _)
  have ht := (h i j).coeff hn
  rw [coeff_add,coeff_add,← g.new_paired hσ,← g.new_paired hσ,← hv,← hv,← two_mul,← two_mul] at ht
  exact hij (mul_left_cancel₀ (by norm_num : (2:ℚ[X]) ≠ 0) ht)

theorem mirror (v : View r t) (hm : 4 ≤ m)
    (hp : ∃ i, t.γ (Y₀ i) ≠ t.γ (X₀ i)) :
    ∃ σ I J, Mirror r t e σ X₀ Y₀ I J := by
  obtain ⟨σ,hσ⟩ := g.width
  obtain ⟨P,Q,hB,hJ,hE⟩ := g.projected_twins hσ v hm hp
  have hh : Twin (σ+(t.geo+1)) X₀ Y₀ P Q (r.B e) := by
    intro i j
    exact unscale_pair (g.B_close hσ (g.left_all i) (g.right_all j))
      (g.B_close hσ (g.left_all (P i)) (g.right_all (Q j))) (hB i j)
  have he := g.same_opposite hh (by have := g.next.bounded;have := v.geo;omega)
  subst Q
  obtain ⟨I,hI⟩ := g.off_center hσ hB (Nat.succ_pos _)
  refine ⟨σ,I,P I,hσ,hI,hh.cancel I,(hE.old g.toIndex g.trail).cancel I,?_⟩
  have hz := Close.coeff ((hJ.old g.toIndex v.trail).cancel I)
    (show t.geo < t.geo + (t.geo + 1) by omega)
  rw [coeff_sub,coeff_sub] at hz
  rw [← old_head v.trail (g.left_all I) (g.right_all I),
    ← old_head v.trail (g.right_all (P I)) (g.left_all (P I))]
  simpa only [oldColumn,skipCost_coeff,add_zero] using hz

end Duo
end StanleyM3.Disjoint
