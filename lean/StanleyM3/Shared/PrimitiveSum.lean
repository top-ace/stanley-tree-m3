module
public import StanleyM3.Shared.Image

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)
open Connected (S geo)
def valOut (a j : ℕ) (A : R) :=
  geo (pderiv (j+1) (complete a A)) +
    (X-1)*(if j+1 ≤ a then geo (layer A (a-(j+1))) else 0)

def valInt (a j : ℕ) (A : Z) :=
  geoZ (pderiv (j+1) (completeZ a A)) +
    (X-1)*(if j+1 ≤ a then geoZ (pieceZ (a-(j+1)) A) else 0)

theorem val_cast (a j : ℕ) (A : Z) :
    castPoly ℚ (valInt a j A) = valOut a j (embed A) := by
  rw [valInt,map_add,map_mul,map_sub,map_one,show castPoly ℚ X = X by simp [castPoly],
    geo_cast,pd_cast,completeZ_cast,valOut]
  split <;> simp [geo_cast,pieceZ_cast]

theorem val_sub (a j : ℕ) (A B : R) :
    valOut a j (A-B) = valOut a j A - valOut a j B := by
  have e : complete a (A-B) = complete a A - complete a B := by
    simp only [complete,layer,map_sub,coeff_sub,mul_sub,Finset.sum_sub_distrib]
  simp only [valOut,e,map_sub,layer,coeff_sub]
  split <;> ring

theorem val_mul (a j : ℕ) (n : ℤ) (F : Z) :
    valInt a j (MvPolynomial.C n*F) = C n * valInt a j F := by
  have hs (i : ℕ) : pieceZ i (MvPolynomial.C n*F) = MvPolynomial.C n * pieceZ i F := by
    rw [pieceZ,weightZ,map_mul,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,coeff_C_mul]
    rfl
  have he : completeZ a (MvPolynomial.C n*F) = MvPolynomial.C n * completeZ a F := by
    rw [completeZ,completeZ,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs,mul_left_comm]
  rw [valInt,he,MvPolynomial.pderiv_C_mul,map_mul,hs,map_mul,show geoZ (MvPolynomial.C n) = C n
    by simp [geoZ],valInt]
  split <;> ring

theorem marked_sum (ha : ∀ x ∈ l, x.order = a) (j : ℕ) :
    X * Connected.marks (j+1) l = valOut a j (l.map P).sum := by
  rw [Connected.marks_mul, Connected.sum_U ha,Connected.sum_S_coeff ha];rfl

def differenceZ (l h : Multiset RTree) := (l.map Pz).sum-(h.map Pz).sum

theorem relation_Z (q : Pair a m s l h u u) (j : ℕ) :
    geoZ ((Lz (node (l+u))).coeff (j+1)) - geoZ ((Lz (node (h+u))).coeff (j+1)) =
      -valInt a j (differenceZ l h) := by
  apply cast_inj
  rw [map_sub,geo_L,geo_L,map_neg,val_cast,differenceZ,delta_sum_cast,val_sub,
    ← marked_sum q.left,← marked_sum q.right]
  have he := congrArg (fun F => geo (pderiv (j+1) F)) q.eqU
  rw [Connected.geo_derivative,Connected.geo_derivative,children_node,children_node,
    Connected.marks_add,Connected.marks_add] at he
  linear_combination he

theorem sum_nonzero (q : Pair a m s l h u u) (K : Type) [Field K] (n : ℤ) (hn : (n:K) = 0) :
    ¬ MvPolynomial.C n ∣ differenceZ l h := by
  rintro ⟨F,hF⟩
  apply q.node_ne
  apply sImage_injective K
  ext i : 2
  rw [sImage_coeff,sImage_coeff,← sub_eq_zero,← map_sub]
  cases i with
  | zero => rw [Lz_zero,Lz_zero,sub_self,map_zero]
  | succ i =>
    rw [relation_Z q,hF,val_mul,map_neg,map_mul,show castPoly K (C n) = 0 by
      simp [castPoly];rw [← map_intCast (C : K →+* K[X]),hn,map_zero],zero_mul,neg_zero]

theorem sum_primitive (q : Pair a m s l h u u) (n : ℕ) [Fact n.Prime] :
    ¬ MvPolynomial.C (n:ℤ) ∣ differenceZ l h :=
  sum_nonzero q (ZMod n) _ (by simp)

end StanleyM3.Shared
