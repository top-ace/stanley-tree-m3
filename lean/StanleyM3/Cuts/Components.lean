module
public import StanleyM3.Polynomials
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section
noncomputable section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

def block (G : SimpleGraph V) (v : V) := univ.filter (G.Reachable v)
def blocks (G : SimpleGraph V) := univ.image (block G)
def others (G : SimpleGraph V) (v : V) := (blocks G).erase (block G v)
def mon (s : Finset (Finset V)) : R := ∏ c ∈ s, p c.card

variable {G : SimpleGraph V} {v u : V} {c : Finset V}

@[simp] theorem mem_block : u ∈ block G v ↔ G.Reachable v u := by simp [block]

@[simp] theorem block_mem (G : SimpleGraph V) (v : V) : block G v ∈ blocks G := by
  exact mem_image.mpr ⟨v,mem_univ _,rfl⟩

theorem mem_blocks : c ∈ blocks G ↔ ∃ x, block G x = c := by simp [blocks]

theorem eq_block : block G v = block G u ↔ G.Reachable v u := by
  constructor
  · intro h
    exact mem_block.mp (h.symm ▸ (show u ∈ block G u from mem_block.mpr .rfl))
  intro h
  ext x
  simp only [mem_block]
  exact ⟨h.symm.trans,h.trans⟩

theorem mem_others : c ∈ others G v ↔ ∃ x, ¬ G.Reachable x v ∧ block G x = c := by
  rw [others,mem_erase,mem_blocks]
  constructor
  · rintro ⟨hne,x,rfl⟩
    exact ⟨x,mt eq_block.mpr hne,rfl⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨mt eq_block.mp h,_,rfl⟩

theorem size_blocks (G : SimpleGraph V) :
    ∑ c ∈ blocks G, c.card = Fintype.card V := by
  have h : (↑(blocks G) : Set (Finset V)).PairwiseDisjoint id := by
    intro a ha b hb hne
    obtain ⟨x,rfl⟩ := mem_blocks.mp ha
    obtain ⟨y,rfl⟩ := mem_blocks.mp hb
    exact disjoint_left.mpr fun z hx hy =>
      hne (eq_block.mpr ((mem_block.mp hx).trans (mem_block.mp hy).symm))
  have e : (blocks G).biUnion id = univ := by
    apply eq_univ_of_forall
    exact fun x => mem_biUnion.mpr ⟨_,block_mem G x,mem_block.mpr .rfl⟩
  rw [← card_univ,e.symm,card_biUnion h]; rfl

omit [Fintype V] in
theorem mon_pure (s : Finset (Finset V)) : Pure (∑ c ∈ s, c.card) (mon s) := by
  unfold Pure mon
  rw [map_prod,map_prod,Finset.prod_congr rfl (fun c _ => wt_p c.card),
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem complete_mon (G : SimpleGraph V) (v : V) :
    complete (Fintype.card V) (mon (others G v)) = mon (blocks G) := by
  let n := ∑ c ∈ others G v, c.card
  have he : (block G v).card + n = Fintype.card V :=
    (add_sum_erase _ _ (block_mem G v)).trans (size_blocks G)
  have hp := card_pos.mpr (show (block G v).Nonempty from ⟨v,mem_block.mpr .rfl⟩)
  have h : n < Fintype.card V := by omega
  rw [complete,Finset.sum_eq_single_of_mem n (mem_range.mpr h)]
  · rw [layer,mon_pure,Polynomial.coeff_C_mul_X_pow,ite_eq_left (rfl : n = _),
      show Fintype.card V - n = (block G v).card by omega,mul_comm]
    exact Finset.prod_erase_mul _ (fun c : Finset V => p c.card) (block_mem G v)
  intro i _ hi
  rw [layer,mon_pure,Polynomial.coeff_C_mul_X_pow,ite_eq_right hi,mul_zero]

theorem complete_sum {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → R) :
    complete n (∑ i ∈ s, f i) = ∑ i ∈ s, complete n (f i) := by
  simp only [complete,layer,map_sum,Polynomial.finsetSum_coeff,Finset.mul_sum]
  rw [Finset.sum_comm]

end StanleyM3.Cuts
