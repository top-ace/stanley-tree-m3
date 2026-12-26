module
public import StanleyM3.M3.Repeated
public import StanleyM3.HFT.ProfileField
@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)

abbrev castPoly (K : Type) [CommRing K] : ℤ[X] →+* K[X] := mapRingHom (Int.castRingHom K)

theorem cast_inj : Function.Injective (castPoly ℚ) :=
  Polynomial.map_injective _ Int.cast_injective

def geoZ : Z →+* ℤ[X] :=
  MvPolynomial.eval₂Hom (C.comp (RingHom.id ℤ)) (fun j => X*(1-X)^(j-1))

theorem geo_cast (f : Z) : castPoly ℚ (geoZ f) = Connected.geo (embed f) := by
  have e : (castPoly ℚ).comp geoZ = Connected.geo.comp embed := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [geoZ,castPoly,Connected.geo,embed]
    intro i; simp [geoZ,castPoly,Connected.geo,embed]
  exact DFunLike.congr_fun e f

theorem geo_Uz (x : RTree) : geoZ (Uz x) = X := by
  apply cast_inj
  rw [geo_cast,embed_U,Connected.geo_U]
  simp [castPoly]

def weightZ (f : Z) : Z[X] :=
  MvPolynomial.eval₂Hom (C.comp (MvPolynomial.C : ℤ →+* Z))
    (fun i => C (MvPolynomial.X i)*X^i) f

def pieceZ (n : ℕ) (f : Z) := (weightZ f).coeff n

def completeZ (n : ℕ) (f : Z) := ∑ i ∈ Finset.range n, MvPolynomial.X (n-i) * pieceZ i f

theorem weightZ_cast (f : Z) : (weightZ f).map embed = wt (embed f) := by
  unfold weightZ
  induction f using MvPolynomial.induction_on with
  | C c => simp [wt,embed]
  | add _ _ h g => rw [map_add,Polynomial.map_add,h,g,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,Polynomial.map_mul,h,map_mul,map_mul]
    simp [embed,wt,p]

theorem pieceZ_cast (f : Z) (n : ℕ) : embed (pieceZ n f) = layer (embed f) n := by
  rw [pieceZ,← coeff_map,weightZ_cast];rfl

theorem completeZ_cast (f : Z) (n : ℕ) : embed (completeZ n f) = complete n (embed f) := by
  rw [completeZ,complete,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_mul,pieceZ_cast];simp [embed,p]

theorem pd_cast (f : Z) (i : ℕ) : embed (pderiv i f) = pderiv i (embed f) :=
  MvPolynomial.pderiv_map.symm

theorem sum_P_cast (l : Multiset RTree) : embed (l.map Pz).sum = (l.map P).sum := by
  rw [map_multiset_sum,Multiset.map_map];simp [embed_P]

theorem pieceZ_mul (F G : Z) (i : ℕ) :
    pieceZ i (F*G) = ∑ j ∈ Finset.antidiagonal i, pieceZ j.1 F * pieceZ j.2 G := by
  apply injective
  simp only [pieceZ_cast,map_mul,layer,coeff_mul,map_sum]

theorem delta_sum_cast (l h : Multiset RTree) :
    embed ((l.map Pz).sum-(h.map Pz).sum) = (l.map P).sum-(h.map P).sum := by
  rw [map_sub,sum_P_cast,sum_P_cast]

end StanleyM3.Shared
