module
public import StanleyM3.CutSum

/-! The explicit vertex blocks in the cut sum are exactly the connected
components. The weight of any cut monomial recovers the ambient order. -/
@[expose] public section
noncomputable section
namespace StanleyM3.NW
open SimpleGraph Finset Cuts
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The component containing a vertex, as an index into the cut product. -/
def part (G : SimpleGraph V) (v : V) : ↥(blocks G) := ⟨block G v, block_mem _ _⟩

theorem part_eq {u v : V} : part G u = part G v ↔ G.Reachable u v :=
  Subtype.ext_iff.trans eq_block

theorem part_surjective (G : SimpleGraph V) : Function.Surjective (part G) := by
  rintro ⟨c,hc⟩
  obtain ⟨v,hv⟩ := mem_blocks.mp hc
  exact ⟨v,Subtype.ext hv⟩

theorem part_fiber (G : SimpleGraph V) (c : ↥(blocks G)) :
    (univ.filter fun v => part G v = c) = c.val := by
  obtain ⟨w,rfl⟩ := part_surjective G c
  ext v
  simp only [mem_filter,mem_univ,true_and,part_eq]
  exact reachable_comm.trans mem_block.symm

theorem card_blocks (G : SimpleGraph V) :
    (blocks G).card = Nat.card G.ConnectedComponent := by
  let q : G.ConnectedComponent → ↥(blocks G) :=
    Quot.lift (part G) fun _ _ h => part_eq.mpr h
  have h : Function.Bijective q := by
    constructor
    · intro c d
      induction c, d using ConnectedComponent.ind₂ with
      | _ u v => exact fun e => ConnectedComponent.sound (part_eq.mp e)
    · intro c
      obtain ⟨v,rfl⟩ := part_surjective G c
      exact ⟨G.connectedComponentMk v,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective q h),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem card_edges_add_card_blocks (h : G.IsAcyclic) :
    G.edgeFinset.card + (blocks G).card = Fintype.card V := by
  rw [card_blocks,← Set.ncard_coe_finset,coe_edgeFinset,← Nat.card_eq_fintype_card]
  exact h.ncard_edgeSet_add_card_connectedComponent

theorem cutU_pure (G : SimpleGraph V) : Pure (Fintype.card V) (cutU G) := by
  unfold Pure cutU
  rw [map_sum,map_sum,Finset.sum_mul]
  refine sum_congr rfl fun S _ => ?_
  have h := mon_pure (blocks (G.deleteEdges ↑S))
  rwa [size_blocks] at h

theorem cutU_ne_zero (G : SimpleGraph V) : cutU G ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : ℕ => (1 : ℚ))) h
  simp [cutU,mon,p,card_powerset] at he

/-- No connectedness or equal-order hypothesis is needed. -/
theorem card_eq_of_cutU_eq (h : cutU G = cutU H) :
    Fintype.card V = Fintype.card W := by
  by_contra hn
  have he := congrArg (fun a => layer a (Fintype.card V)) h
  change layer (cutU G) (Fintype.card V) = layer (cutU H) (Fintype.card V) at he
  rw [layer,layer,cutU_pure,cutU_pure,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,ite_eq_right hn] at he
  exact cutU_ne_zero G he

end StanleyM3.NW
