module
public import StanleyM3.Shared.PrimitiveSum
public import StanleyM3.Pairing.Projection
@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT.Profiles

def Qz (x : RTree) : Z := Pz x+Uz x
def θ (k : ℕ) (x : RTree) := parts x k
def weight : Z →+* Z[X] := MvPolynomial.eval₂Hom (C.comp (MvPolynomial.C : ℤ →+* Z))
  (fun i => C (MvPolynomial.X i)*X^i)

theorem embed_Q (x : RTree) : embed (Qz x) = x.Q := by
  rw [Qz,map_add,embed_P,embed_U,Q_eq]

theorem embed_θ (k : ℕ) (x : RTree) : embed (θ k x) = Pairing.label k x :=
  embed_parts x k

theorem weight_embed (f : Z) : (weight f).map embed = wt (embed f) := weightZ_cast f
theorem degree_Qz (x : RTree) : (weight (Qz x)).natDegree ≤ x.order := by
  rw [← natDegree_map_eq_of_injective injective,weight_embed,embed_Q]
  exact (bounds x).1

theorem weight_Qz (x : RTree) :
    weight (Qz x) = weight (Pz x) + C (Uz x)*X^x.order := by
  apply Polynomial.map_injective embed injective
  rw [weight_embed,embed_Q,wt_Q,Polynomial.map_add,weight_embed,embed_P,
    Polynomial.map_mul,Polynomial.map_C,embed_U,Polynomial.map_pow,Polynomial.map_X]

theorem weight_Pz (x : RTree) (i : ℕ) :
    (weight (Pz x)).coeff i = θ i x := by
  apply injective
  rw [← coeff_map,weight_embed,embed_P,embed_θ];rfl

theorem weight_sum (l : Multiset RTree) (i : ℕ) :
    (weight (l.map Pz).sum).coeff i = (l.map (θ i)).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,map_add,
      coeff_add,weight_Pz,ih]

variable {S : Type} [CommRing S] (φ : Z →+* S)

def series : Z →+* S[X] := (mapRingHom φ).comp weight
def atom (x : RTree) := series φ (Qz x)

theorem series_coeff (F : Z) (i : ℕ) :
    (series φ F).coeff i = φ ((weight F).coeff i) := coeff_map _ _

theorem atom_coeff (hx : x.order = a) (hi : i < a) :
    (atom φ x).coeff i = φ (θ i x) := by
  rw [atom,series_coeff,weight_Qz,coeff_add,weight_Pz,coeff_C_mul_X_pow,hx,
    ite_eq_right hi.ne,add_zero]

theorem atom_unit (x : RTree) : (atom φ x).coeff 0 = 1 := by
  rw [atom_coeff φ rfl x.order_pos,θ,parts_zero,map_one]

theorem atom_embed (x : RTree) : atom embed x = wt x.Q := by
  rw [atom,← embed_Q]
  exact weight_embed _

theorem atom_low (hx : x.order = a) (hy : y.order = a) (hk : k ≤ a) (h : Agree k x.P y.P) :
    X^k ∣ atom φ x - atom φ y := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub,atom_coeff φ hx (hi.trans_le hk),atom_coeff φ hy (hi.trans_le hk),sub_eq_zero]
  exact congrArg φ (injective (by rw [embed_θ,embed_θ];exact h i hi))

theorem sum_degree (ha : ∀ x ∈ l, x.order = a) (hp : 0 < a) :
    (weight (l.map Pz).sum).natDegree < a := by
  rw [← natDegree_map_eq_of_injective injective,weight_embed,sum_P_cast]
  exact sum_P_degree ha hp

theorem weight_one (F : Z) : (weight F).eval 1 = F := by
  apply injective
  rw [← eval_map_apply,map_one,weight_embed,wt_one]

end StanleyM3.Shared
