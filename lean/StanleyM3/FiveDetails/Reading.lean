module
public import StanleyM3.FiveDetails.Read

/-! Algebraic expression of the tangent in terms of remainders on the paired rows. -/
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


def remain (k : ℕ) (x : Fin m → RTree) (i : Fin m) := Gamma.rem k (x i)

theorem pd_product (hx : ∀ i,(x i).order=a) (ha : 0<a) (S : Finset (Fin m)) :
    pderiv a (∏ i ∈ S,(x i).Q)=(∏ i ∈ S,(C (x i).Q+X)).coeff 1 := by
  have h₀ : Pairing.Direction a 0 (fun _ => 0) (Pairing.part a) :=
    Pairing.Direction.free ha le_rfl (by omega) rfl
  have hh : ∀ t ∈ S.val.map x,t.order=a := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ht
    exact hx i
  have he := Pairing.pencil_coeff (f:=fun _ => 1) h₀ hh
    (fun t ht => top_deriv (hh t ht)) 1
  simp only [pow_one,Pairing.part_apply,Cross.forest_list,Nat.factorial_one,one_smul,
    Pairing.pencil,Pairing.linProd,Multiset.map_map,Function.comp_def,map_one,mul_one] at he
  exact he

theorem map_mark (φ : R →ₐ[ℚ] R) (U : Fin m → R) (S : Finset (Fin m)) (n : ℕ) :
    φ ((∏ i ∈ S,(C (U i)+X)).coeff n)=(∏ i ∈ S,(C (φ (U i))+X)).coeff n := by
  change φ.toRingHom _=_
  rw [← coeff_map,Polynomial.map_prod]
  simp only [Polynomial.map_add,map_C,map_X];rfl

def observed (M : Op) (k : ℕ) (x y : Fin m → RTree) :=
  (pencil (remain k x) (move M x)).coeff 1-(pencil (remain k y) (move M y)).coeff 1

variable (p : Point g x y q w j)
include p

theorem Motion.read_half (d₀ : Motion a k l h M) (b : Fin m) {L : Fin m → RTree}
    {t : Multiset RTree} (hL : univ.val.map L=t) (ht : ∀ i,L i∈l+h) :
    sample a k (center a k x b) (pderiv a (M (forest t))) =
      clearMarks a k ((pencil (remain k L) (move M L)).coeff 1) := by
  rw [d₀.of_forest hL,pencil_coeff,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  have hv := d₀.constant p (ht i)
  rw [pderiv_mul,hv.1,zero_mul,zero_add,pd_product (fun i => g.maximal _ (ht i)) g.pos,
    map_mul,map_mul,sample_fixed hv.1 hv.2,move,clear_fixed hv.1 hv.2,
    map_mark (U:=fun i => (L i).Q),map_mark (U:=remain k L)]
  simp only [remain,p.at_rem b (ht _)]

theorem Motion.read (d₀ : Motion a k l h M) (b : Fin m) :
    sample a k (center a k x b) (pderiv a (M (core l h))) =
      clearMarks a k (observed M k x y) := by
  rw [core,map_sub,map_sub,map_sub,d₀.read_half p b p.left p.inL,
    d₀.read_half p b p.right p.inR,observed,map_sub]

theorem Motion.tangent_read (d₀ : Motion a k l h M) (b : Fin m)
    (hh : CostLow (freePrice a k) n (M (core l h))) :
    sample a k 0 (part (freePrice a k) n (pderiv a (M (core l h))))=
      clearMarks a k (layer (observed M k x y) n) := by
  have ha : a-k≠a := by have := g.short;have := g.positive;omega
  rw [← p.read_sample b (Cross.zero_partial (Cross.price_a ..) hh),d₀.read p b,part,clear_cost ha]
  exact clear_layer ..

end StanleyM3.FiveDetails
