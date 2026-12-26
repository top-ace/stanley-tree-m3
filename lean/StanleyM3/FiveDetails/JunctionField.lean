module
public import StanleyM3.FiveDetails.Functional

/-! Junction alternative for an arbitrary linear functional on the paired rows over the fraction field. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}
open scoped nonZeroDivisors
def samples (U : Fin m → R) (n : ℕ) (i : Fin m) := emb (layer (U i) n)
variable (D : (Fin m → Fr) →ₗ[Fr] Fr)

theorem clear_functional :
    ∃ B : R,B≠0 ∧ ∃ W : Fin m → R,∀ U n, emb (probe W U n)=emb B*D (samples U n) := by
  let F := fun i => D (Pi.single i 1)
  obtain ⟨B,hB⟩ := IsLocalization.exist_integer_multiples_of_finite (R⁰) F
  have he : ∀ i,∃ A : R,emb A=emb B.val * F i := by
    intro i
    obtain ⟨A,hA⟩ := hB i
    rw [Algebra.smul_def] at hA
    exact ⟨A,hA⟩
  choose W hW using he
  refine ⟨B.val,mem_nonZeroDivisors_iff_ne_zero.mp B.property,W,fun U n => ?_⟩
  have hs : samples U n=∑ i,samples U n i • (Pi.single i (1:Fr) : Fin m → Fr) := by
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp
  calc
    emb (probe W U n) = emb B.val * D (∑ i,samples U n i • (Pi.single i (1:Fr) : Fin m → Fr)) := by
      rw [probe,map_sum,map_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [map_mul,hW,map_smul,smul_eq_mul]
      unfold F samples;ring
    _ = _ := by rw [← hs]

variable (p : Point g x y q w j)
include p

theorem Point.junction_field (hh : ∀ i < j-k,D (samples (jump a j x y) i)=0) (n : ℕ) :
    D (samples (jump a j x y) n)=D (samples (pairedLabel j x y) n) := by
  obtain ⟨B,hB,W,he⟩ := clear_functional D
  apply mul_left_cancel₀ (Pairing.emb_ne hB)
  rw [← he,← he]
  apply congrArg emb
  apply p.probe_integral
  intro i hi
  apply Pairing.emb_injective
  rw [he,hh i hi,mul_zero,map_zero]

/-- Equation junction, for any linear functional applied to one weight at a time. -/
theorem Point.junction_alternative (hl : ∀ i < n,D (samples (jump a j x y) i)=0)
    (hn : D (samples (jump a j x y) n)≠0) :
    n≤j-k-1 ∨ (n=j ∧ j=q ∧ D (fun i => emb (layer ((x i).P-(y i).P) q))≠0) := by
  by_cases h : n<j-k
  · exact .inl (by omega)
  rw [p.junction_field D (fun i hi => hl i (by omega))] at hn
  have he : n=j := by
    by_contra hne
    apply hn
    rw [show samples (pairedLabel j x y) n=0 by
      funext i;rw [samples,pairedLabel,layer_pure_zero (layer_pure ..) hne,map_zero];rfl,map_zero]
  rw [he,show samples (pairedLabel j x y) j=(fun i => emb (layer ((x i).P-(y i).P) j)) by
    funext i;rw [samples,pairedLabel,Cross.layer_self (layer_pure ..)]] at hn
  have hj : j=q := by
    by_contra hi
    apply hn
    have hz : (fun i => emb (layer ((x i).P-(y i).P) j))=0 := by
      funext i
      rw [Path.layer_sub,p.pair_agree i _ (lt_of_le_of_ne p.through hi),sub_self,map_zero];rfl
    rw [hz,map_zero]
  rw [hj] at hn
  exact .inr ⟨he,hj,hn⟩

end StanleyM3.FiveDetails
