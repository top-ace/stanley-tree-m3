module
public import StanleyM3.FiveDetails.Rows
public import StanleyM3.Cross.PairedAction
public import StanleyM3.Gamma.Kernel

/-! The differentiated row of highest mark degree. -/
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


def pencil (L U : Fin m → R) := ∑ i,C (U i)*∏ t ∈ univ.erase i,(C (L t)+X)

theorem pencil_coeff (L U : Fin m → R) (r : ℕ) : (pencil L U).coeff r=
    ∑ i,U i * (∏ t ∈ univ.erase i,(C (L t)+X)).coeff r := by
  simp only [pencil,finsetSum_coeff,coeff_C_mul]

theorem pencil_at (L U : Fin m → R) (i : Fin m) :
    (pencil L U).eval (-L i) = U i*∏ t ∈ univ.erase i,(L t-L i) := by
  simp only [pencil,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X,← sub_eq_add_neg]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  intro t _ ht
  rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm ht,mem_univ _⟩) (sub_self _),mul_zero]

theorem pencil_linear (L U : Fin m → R) (A : R) :
    pencil L (fun i => A*U i)=C A*pencil L U := by
  simp only [pencil,map_mul,mul_sum,mul_assoc]

theorem pencil_shift (L U : Fin m → R) (A : R) :
    pencil (fun i => A+L i) U=(pencil L U).comp (X+C A) := by
  simp only [pencil,Polynomial.sum_comp,mul_comp,C_comp,Polynomial.prod_comp,add_comp,X_comp,map_add]
  simp only [add_left_comm,add_comm]

theorem pencil_nodes : pencil (nodes k x) (jump a j x y) =
    -Gamma.projection k x y (slope (a-j)) := by
  simp only [pencil,nodes,jump,slopeAt,Gamma.projection,Gamma.kernel,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by simp only [map_sub];ring

theorem upper_kernel (x : Fin m → RTree) (A : ℕ) (i : Fin m) (hn : r+t=m-1) :
    (∏ b ∈ univ.erase i,(C (slope A (x b))+X)).coeff r =
    (∏ b ∈ univ.erase i,((1:R[X])+X*C (slope A (x b)))).coeff t := by
  let L := (univ.erase i).val.map x
  have hl : L.card=m-1 := by simp [L]
  have ht := Pairing.lin_sel (slope A) L (j:=r) (by omega)
  rw [hl,show m-1-r=t by omega] at ht
  simp only [Pairing.linProd,sel,L,Multiset.map_map,Function.comp_def,map_one,mul_one] at ht
  exact ht

variable (p : Point g x y q w j)
include p

theorem Motion.highest (d₀ : Motion a k l h M) (ht : r+t=m-1) :
    mix a (a-k) r t (M (core l h)) =
    (r.factorial*t.factorial) • (pencil (slopeAt a k x) (change M x y)).coeff r := by
  rw [core,map_sub,d₀.of_forest p.left,d₀.of_forest p.right,mix_sub,
    Cross.mix_sum,Cross.mix_sum,← sum_sub_distrib,pencil_coeff,smul_sum]
  apply sum_congr rfl
  intro i _
  have hh : r+t=(univ.erase i).card := by simpa using ht
  have aux {b : RTree} (hb : b ∈ l+h) (F : R) :
      mix a (a-k) r t (M b.Q * F) = M b.Q * mix a (a-k) r t F := by
    rw [mix,pd_const_mul (d₀.constant p hb).1,pd_const_mul (d₀.constant p hb).2];rfl
  rw [aux (p.inL i),aux (p.inR i),Cross.mix_list p.left_order p.high_z _ hh,
    Cross.mix_list p.right_order p.high_z _ hh]
  simp only [change,move,slopeAt,p.paired,upper_kernel x (a-k) i ht,
    sub_mul,mul_smul_comm,smul_sub]

theorem Point.raw_highest (ht : r+t=m-1) :
    mix a (a-k) r t (pderiv (a-j) (core l h)) =
    (r.factorial*t.factorial) • (pencil (slopeAt a k x) (jump a j x y)).coeff r :=
  p.new.highest p ht

theorem Point.pencil_at (i : Fin m) :
    (pencil (slopeAt a k x) U).eval (-slopeAt a k x i)=U i*Gamma.discr x k i := by
  rw [FiveDetails.pencil_at]
  simp only [p.node_diff,nodes,Gamma.discr]

end StanleyM3.FiveDetails
