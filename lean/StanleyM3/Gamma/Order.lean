module
public import StanleyM3.Gamma.Frame

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open HFT.IntegralTree (Pz embed)
namespace Frame
variable (f : Frame g x y q w)
include f

theorem small : w < a := f.value ▸ g.gap_lt

theorem before : q < w := by
  have hv := Nat.mul_pos (show 0 < m-1 by have := g.three;omega) g.positive
  have := f.order
  omega

theorem high : k < q ∧ q < a := ⟨f.above,f.before.trans f.small⟩

theorem diagP (i : Fin m) : Starts q ((y i).P-(x i).P) := by
  rw [← f.diag i]
  exact starts (sub_ne_zero.mpr fun e => g.separate (f.memL i) (f.memR i) (P_injective e.symm))

theorem diagQ (i : Fin m) : Starts q ((y i).Q-(x i).Q) :=
  (f.diagP i).congr (((Path.truncate_Q _).sub
    (show Agree (y i).order (x i).Q (x i).P by
      rw [g.right _ (f.memR i),← g.left _ (f.memL i)]
      exact Path.truncate_Q _)).symm.mono (by rw [g.right _ (f.memR i)];have := f.high;omega))

theorem total : Starts w ((l.map P).sum-(h.map P).sum) := by
  rw [← f.value,gap,discrepancy,ite_eq_left rfl]
  exact starts (sub_ne_zero.mpr (g.big_first rfl).1)

omit f in
theorem layer_sum_P (t : Multiset RTree) (i : ℕ) :
    emb (embed ((weight (t.map Pz).sum).coeff i)) = emb (layer (t.map P).sum i) := by
  rw [← coeff_map,weight_embed,sum_P_cast];rfl

theorem clearance (sg : Segment g d) : w < a-d := by
  by_contra! hd
  let φ := emb.comp HFT.IntegralTree.embed
  have hp (t : Multiset RTree) (ht : ∀ x ∈ t, x.order=a) (i : ℕ) (hi : i < a) :
      (t.map (atom φ)).sum.coeff i = emb (layer (t.map P).sum i) := by
    rw [lower_coeff φ ht hi];exact layer_sum_P t i
  have hv : X^(a-d) ∣ (l.map (atom φ)).sum-(h.map (atom φ)).sum := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,hp _ g.left _ (by omega),hp _ g.right _ (by omega),← map_sub,
      ← Path.layer_sub,layers_agree f.total.1 (hi.trans_le hd),map_zero]
  have he := sg.equality (fun _ h => Multiset.mem_add.mpr (.inl h))
    (fun _ h => Multiset.mem_add.mpr (.inr h)) hv
  have hh := congrArg (fun P : Fr[X] => P.coeff w) he
  simp only [hp _ g.left _ f.small,hp _ g.right _ f.small] at hh
  apply f.total.2
  rw [Path.layer_sub,sub_eq_zero]
  exact emb_injective hh

theorem common_cut (sg : Segment g d) (hj : j ≤ d+k) (hu : j ≤ (m-2)*k) :
    2*j < a ∧ q+j < a := by
  have h₁ : (m-1)*k=(m-2)*k+k := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by have := g.three;omega]
  have := f.order
  have := f.clearance sg
  omega

end Frame

end StanleyM3.Gamma
