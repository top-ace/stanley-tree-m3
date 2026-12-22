module
public import StanleyM3.HFT.AllIndices

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.IntegralTree
open RTree Polynomial
variable {x y z : RTree} {f : R} {r i : ℕ}

abbrev Z := MvPolynomial ℕ ℤ
def embed : Z →+* R := MvPolynomial.map (Int.castRingHom ℚ)
theorem injective : Function.Injective embed :=
  MvPolynomial.map_injective _ Int.cast_injective

def assemble (s : Multiset Z[X]) : Z[X] :=
  let L := X*s.prod
  L + C (∑ i ∈ Finset.Ico 1 (L.natDegree+1), MvPolynomial.X i * L.coeff i)

def Dz (x : RTree) : Z[X] := fold assemble x
def Lz (x : RTree) : Z[X] := X*(x.children.map Dz).prod
def Uz (x : RTree) : Z :=
  ∑ i ∈ Finset.Ico 1 ((Lz x).natDegree+1), MvPolynomial.X i * (Lz x).coeff i

theorem Dz_eq (x : RTree) : Dz x = Lz x + C (Uz x) := by
  rw [← node_children x]
  unfold Dz Uz Lz
  rw [fold_node,children_node]; rfl

theorem realize (x : RTree) :
    (Dz x).map embed = x.D ∧ (Lz x).map embed = x.L ∧ embed (Uz x) = x.U := by
  induction x using RTree.induction with
  | h s ih =>
    have hl : (Lz (node s)).map embed = (node s).L := by
      rw [Lz,L_eq,children_node,Polynomial.map_mul,Polynomial.map_X,
        Polynomial.map_multiset_prod,Multiset.map_map]
      exact congrArg (fun l : Multiset R[X] => X*l.prod)
        (Multiset.map_congr rfl fun y hy => (ih y hy).1)
    have hd := natDegree_map_eq_of_injective injective (Lz (node s))
    rw [hl,L_degree] at hd
    have hu : embed (Uz (node s)) = (node s).U := by
      rw [Uz,← hd,map_sum,High.completion_sum _ le_rfl]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,← hl,coeff_map]
      exact congrArg (· * _) (MvPolynomial.map_X _ i)
    exact ⟨by rw [Dz_eq,Polynomial.map_add,Polynomial.map_C,hl,hu,D_eq],hl,hu⟩

theorem embed_D (x : RTree) : (Dz x).map embed = x.D := (realize x).1
theorem embed_L (x : RTree) : (Lz x).map embed = x.L := (realize x).2.1
theorem embed_U (x : RTree) : embed (Uz x) = x.U := (realize x).2.2

theorem Lz_degree (x : RTree) : (Lz x).natDegree = x.order := by
  rw [← natDegree_map_eq_of_injective injective,embed_L,L_degree]

theorem Dz_monic (x : RTree) : (Dz x).Monic :=
  monic_of_injective injective (by rw [embed_D]; exact x.D_monic)

theorem Dz_degree (x : RTree) : (Dz x).natDegree = x.order := by
  rw [← natDegree_map_eq_of_injective injective,embed_D,D_degree]

def piece (x : RTree) (i : ℕ) : Z := (Lz x).coeff (x.order-i)
def Pz (x : RTree) : Z := (Lz x).eval 1

theorem embed_piece (x : RTree) (hi : i ≤ x.order) : embed (piece x i) = layer x.P i := by
  rw [piece,← coeff_map,embed_L,L,coeff_reflect,revAt_le (Nat.sub_le ..),Nat.sub_sub_self hi]
  rfl

theorem embed_P (x : RTree) : embed (Pz x) = x.P := by
  rw [Pz,← eval_map_apply,map_one,embed_L,L]
  let _ : Invertible (1:R) := ⟨1,one_mul _,one_mul _⟩
  simpa [eval₂_id,wt_one] using eval₂_reflect_mul_pow (RingHom.id R) 1 _ _ x.P_degree.le

theorem coeff_embed (F : Z) (i : ℕ →₀ ℕ) :
    (embed F).coeff i = (F.coeff i : ℚ) :=
  MvPolynomial.coeff_map _ _ _

theorem pure_Uz (x : RTree) : (Uz x).coeff (Finsupp.single 1 x.order) = 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [← coeff_embed,embed_U,pure_coeff_U,Int.cast_one]

end StanleyM3.HFT.IntegralTree
