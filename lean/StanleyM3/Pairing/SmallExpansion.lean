module
public import StanleyM3.Pairing.CleanTop

/-! Explicit second coefficients at lengths three and four. Only the
middleTerm coefficient at length four involves a mixed power sum. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem peel (hc : l.card = n+1) : ∃ x t, l = x ::ₘ t ∧ t.card = n := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < l.card by omega)
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.card_cons] at hc
  exact ⟨x,t,rfl,by omega⟩

theorem lin_empty (g f : RTree → R) (n : ℕ) : (linProd g f 0).coeff (n+1) = 0 := by
  simp only [linProd,Multiset.map_zero,Multiset.prod_zero,coeff_one];simp

theorem sel_empty (f : RTree → R) (n : ℕ) : sel f 0 (n+1) = 0 := by
  simp only [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one];simp

theorem coeff_three (f : RTree → R) (hc : l.card = 3) :
    (linProd (offset k 0) f l).coeff 2 = -sel f l 2 := by
  obtain ⟨x,t₁,rfl,ht₁⟩ := peel hc
  obtain ⟨y,t₂,rfl,ht₂⟩ := peel ht₁
  obtain ⟨z,t,rfl,ht⟩ := peel ht₂
  rw [Multiset.card_eq_zero.mp ht]
  simp only [lin_coeff,lin_empty,lin_zero,product,sel_cons,sel_zero,sel_empty,offset,scalar,
    map_zero,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero]
  ring

def middleTerm (g f : RTree → R) (l : Multiset RTree) :=
  (l.map g).sum * sel f l 2 - (l.map f).sum * (l.map fun z => g z*f z).sum +
  (l.map fun z => g z*f z^2).sum

set_option maxHeartbeats 800000 in
theorem coeff_four (f : RTree → R) (hc : l.card = 4) :
    (linProd (offset k 1) f l).coeff 2 - (linProd (offset k 0) f l).coeff 2 =
      (linProd (label k) f l).coeff 2 - middleTerm (label k) f l := by
  obtain ⟨x,t₁,rfl,ht₁⟩ := peel hc
  obtain ⟨y,t₂,rfl,ht₂⟩ := peel ht₁
  obtain ⟨z,t₃,rfl,ht₃⟩ := peel ht₂
  obtain ⟨w,t,rfl,ht⟩ := peel ht₃
  rw [Multiset.card_eq_zero.mp ht]
  simp only [lin_coeff,lin_empty,lin_zero,product,sel_cons,sel_zero,sel_empty,offset,scalar,
    middleTerm,map_zero,map_one,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
    Multiset.prod_zero,Multiset.sum_cons,Multiset.sum_zero]
  ring

end StanleyM3.Pairing

