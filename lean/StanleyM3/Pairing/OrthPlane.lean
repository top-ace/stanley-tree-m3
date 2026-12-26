module
public import StanleyM3.Pairing.OrthSum

/-! Three-dimensional self-orthogonality and inversion of the common
prefix. In the inverse product below weight 2k, at least one factor
in each convolution term is constant across the six entries. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {U V W : Vec Fr 3} {f g : RTree → R}

theorem orth_line (hu : contrast Fr 3 V = 0) (ht : form Fr 3 U V = 0)
    (hw : W ∈ affineLine U) : form Fr 3 W V = 0 := by
  obtain ⟨c,d,rfl⟩ := line_mem.mp hw
  rw [map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    ht,form_apply,one_mul,hu,smul_zero,smul_zero,zero_add]

theorem orth_plane (ha : Apart U) (hv : Vanish U V 2) (hn : V ∉ affineLine U)
    (h₀ : contrast Fr 3 W = 0) (h₁ : form Fr 3 U W = 0)
    (h₂ : form Fr 3 V W = 0) : W ∈ affinePlane U V := by
  rw [self_orthogonal_three rfl ha hv hn,LinearMap.BilinForm.mem_orthogonal_iff]
  intro X hX
  obtain ⟨c,d,e,rfl⟩ := plane_mem.mp hX
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h₁,h₂,form_apply,
    one_mul,h₀,smul_zero,zero_add]

namespace Unmatched
variable (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
include w

theorem plane_ready (hc : contrast Fr 3 V = 0) (ht : form Fr 3 (D.col (label k)) V = 0)
    (hs : form Fr 3 V V = 0) : Vanish (D.col (label k)) V 2 := by
  have hk := w.positive
  have h₁ := w.label_sum_zero D (i := k) (by omega)
  have h₂ := w.label_form_zero D (i := k) (by omega)
  rw [form_apply] at ht hs h₂
  intro i j hij
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;>
    first | omega | simp only [pow_zero,pow_one,sq,mul_one,one_mul,contrast_one,hc,ht,hs,h₁,h₂]

theorem inverse_common (hi : i < k) :
    ∃ c : Fr, D.level (invPoly (a+k)) i = c • (1:Vec Fr 3) := by
  apply D.col_common
  intro x hx y hy
  exact inv_agree (Layers.qagree w.toPair (by have := w.short;omega)
    w.failure.prefix hx hy) (by omega) i hi

theorem inverse_back {S : Submodule Fr (Vec Fr 3)} (hc : (1:Vec Fr 3) ∈ S)
    (hy : ∀ j < 2*k, D.level (invPoly (a+k)) j ∈ S) (hi : i < 2*k) :
    D.col (label i) ∈ S := by
  have hk := w.short
  rw [← D.level_Q w.toPair (show i < a by omega)]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hh : D.level (fun z => invPoly (a+k) z * z.Q) i ∈ S := by
      rw [D.level_congr (f := fun z => invPoly (a+k) z*z.Q) (g := fun _ => 1)
        (fun z _ => inv_identity (a+k) z) (by omega)]
      rw [Deck.level,D.col_const]
      exact S.smul_mem _ hc
    have h₀ : D.level (invPoly (a+k)) 0 = 1 := by
      funext p
      rw [Deck.level,Deck.col_apply,inv_const (by omega),map_one]
      rfl
    rw [D.level_mul,← add_sum_erase _ _ (show (0,i) ∈ antidiagonal i by simp),
      h₀,one_mul] at hh
    apply (S.add_mem_iff_left _).mp hh
    apply Submodule.sum_mem
    rintro ⟨t,v⟩ hv
    simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at hv
    by_cases ht : t < k
    · obtain ⟨c,hc⟩ := w.inverse_common D ht
      rw [hc,smul_mul_assoc,one_mul]
      exact S.smul_mem c (ih v (by omega) (by omega))
    have hvk : v < k := by omega
    rw [D.level_Q w.toPair (show v < a by omega)]
    obtain ⟨c,hc⟩ := D.col_common (f := label v) (w.failure.prefix v hvk)
    rw [hc,mul_smul_comm,mul_one]
    exact S.smul_mem c (hy _ (by omega))

end Unmatched
end StanleyM3.Pairing

