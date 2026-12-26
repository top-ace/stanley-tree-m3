module
public import StanleyM3.NW.Colorings
public import StanleyM3.NW.PowerSums

/-! ## The chromatic symmetric function and the cut polynomial

We use all finite palettes, with the variable indexed by `i : Fin k`
representing colour `i+1`. For a finite graph each colouring by positive
integers occurs in a finite palette, and each monomial involves finitely
many colours. Hence these finite specializations encode the ordinary
chromatic symmetric function coefficient by coefficient.

For forests every spanning subgraph has |E| = |V| − #components.
Consequently the same involution on the power-sum variables implements
the inclusion-exclusion signs for every order of the graph. -/
@[expose] public section
noncomputable section
namespace StanleyM3.NW
open SimpleGraph Finset Cuts
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The ordinary chromatic symmetric function as its full family of
finite truncations. The summation is over proper graph colourings. -/
def X (G : SimpleGraph V) (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  coloringSum G (fun i : Fin k => MvPolynomial.X i)

theorem X_apply (G : SimpleGraph V) (k : ℕ) :
    X G k = ∑ c : G.Coloring (Fin k), ∏ v, MvPolynomial.X (c v) := rfl

/-- For positive j the sign is (-1)^(j−1). Using j+1 avoids subtraction
and extends the involution to the ambient polynomial ring. -/
def twist : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun j => (-1) ^ (j + 1) * p j

@[simp] theorem twist_p (j : ℕ) : twist (p j) = (-1) ^ (j + 1) * p j :=
  MvPolynomial.aeval_X _ _

theorem twist_twice (F : R) : twist (twist F) = F := by
  have he : twist.comp twist = AlgHom.id ℚ R := by
    ext j : 1
    change twist (twist (p j)) = p j
    rw [twist_p,map_mul,map_pow,map_neg,map_one,twist_p,← mul_assoc,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  exact DFunLike.congr_fun he F

theorem twist_mon (h : G.IsAcyclic) :
    twist (mon (blocks G)) = (-1) ^ G.edgeFinset.card * mon (blocks G) := by
  unfold mon
  rw [map_prod]
  simp_rw [twist_p]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,sum_add_distrib,size_blocks,sum_const,
    smul_eq_mul,mul_one,← card_edges_add_card_blocks h,add_assoc,pow_add,pow_add,
    ← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]

/-- Uniform substitution formula for any finite palette and rational algebra. -/
theorem coloringSum_eq_cutU {α B : Type} [Fintype α] [CommRing B] [Algebra ℚ B]
    (h : G.IsAcyclic) (x : α → B) :
    coloringSum G x = MvPolynomial.aeval (fun j => ∑ i, x i ^ j) (twist (cutU G)) := by
  rw [coloringSum_expansion,cutU,map_sum,map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [twist_mon (h.anti (G.deleteEdges_le ↑S)),map_mul,map_pow,map_neg,map_one,mon,map_prod]
  simp only [p,MvPolynomial.aeval_X]
  congr
  exact Subsingleton.elim _ _

theorem X_eq_powerSums (h : G.IsAcyclic) (k : ℕ) :
    X G k = powerSums k (twist (cutU G)) :=
  coloringSum_eq_cutU h (fun i : Fin k => MvPolynomial.X i)

/-- The equivalence also holds for disconnected forests, including the empty graph. -/
theorem X_eq_iff_cutU_eq_of_isAcyclic (hG : G.IsAcyclic) (hH : H.IsAcyclic) :
    X G = X H ↔ cutU G = cutU H := by
  constructor
  · intro h
    have he : twist (cutU G) = twist (cutU H) := by
      apply powerSums_injective
      intro k
      rw [← X_eq_powerSums hG,← X_eq_powerSums hH,h]
    rw [← twist_twice (cutU G),← twist_twice (cutU H),he]
  · intro h
    funext k
    rw [X_eq_powerSums hG,X_eq_powerSums hH,h]

/-- Cut data and ordinary chromatic symmetric functions of finite simple
trees determine one another, even across different vertex types. -/
theorem X_eq_iff_cutU_eq (hG : G.IsTree) (hH : H.IsTree) :
    X G = X H ↔ cutU G = cutU H :=
  X_eq_iff_cutU_eq_of_isAcyclic hG.isAcyclic hH.isAcyclic

theorem card_eq_of_X_eq (hG : G.IsTree) (hH : H.IsTree) (h : X G = X H) :
    Fintype.card V = Fintype.card W :=
  card_eq_of_cutU_eq ((X_eq_iff_cutU_eq hG hH).mp h)

end StanleyM3.NW
