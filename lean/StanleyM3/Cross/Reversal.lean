module
public import StanleyM3.Cross.OldSignal

/-! The forced shift and the critical coefficient at a backward step. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)

structure Reversal (a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ : ℕ)
    (l h u v : Multiset RTree) (x y W₀ : Fin 3 → RTree) (P₀ : Fin 3 → List RTree)
    (U : Fin 3 → RTree) (T : List RTree) (F : TripleSeries) : Prop
    extends SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T where
  vector : First3 σ F
  mass : X^(σ+2*k) ∣ ∑ i,F i
  test_old : X^(σ+k+V) ∣ dot3 F (cutE a K x)
  test_new : X^(σ+k+V₁) ∣ dot3 F (cutE a (K+A₀) x)
  critical : Hit (σ+(V₁+R₁)) (dot3 F (cutC (K+A₀) x))
  next_index : V₁+R₁=V+κ
  shifted : 0<κ
  index_lt : κ<V₁
  via : Hit (σ+κ) (phi F (cells (cutC K x) V))
  length_gt : V₁+R₁<d₀

variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
include f p₀ in
theorem SpanPair.reverse (hr : History a 3 s c k w H l h u v x y K d₀ h₀ W₀ P₀)
    (hb : K+A₀ ≤ J)
    (hm : Hit (σ+(V₁+R₁)) (dot3 (gapE a (J+δ) x y) (cutC (K+A₀) x))) :
    ∃ κ,Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T
      (gapE a (J+δ) x y) := by
  have hh := f.old.test p₀ (by omega)
  have hn := f.young.test p₀ hb
  obtain ⟨κ,he,hp,hκ,hf⟩ := f.key p₀.vector p₀.total hm hn hh
  have ht := f.young.order
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  have hd := f.old.long_predecessor p₀ hr (by omega) hp (by omega) hf
  exact ⟨κ,f,p₀.vector,p₀.total,hh,hn,hm,he,hp,hκ,hf,by omega⟩

variable (p₁ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T F)
include p₁

theorem Reversal.kern : Kernel3 k σ κ F :=
  to_kernel p₁.vector p₁.mass p₁.shifted (p₁.index_lt.trans p₁.young.alpha_lt) p₁.via

theorem Reversal.dist : A₀=V :=
  p₁.equal_step p₁.vector p₁.mass p₁.critical p₁.test_new

theorem Reversal.prev_high :
    X^(σ+(V₁+R₁)+1) ∣ dot3 F (cutC K x) := by
  have he := p₁.length_gt
  have hk := p₁.old.width
  exact ((dot_close p₁.vector.low p₁.old.leading).symm.mono (by omega)).dvd
    (mono_dvd p₁.test_old (by omega))

theorem Reversal.prev_reciprocal :
    X^(σ+(V₁+R₁)+1) ∣ singleRow F (cutC K x) := by
  have he := p₁.length_gt
  have hk := p₁.old.width
  have hv := p₁.young.order
  obtain ⟨_,_,_,_,_,_⟩ := p₁.nest
  rw [add_assoc]
  exact reciprocal_high (mono_dvd p₁.mass (by omega)) p₁.vector.low
    (fun i => p₁.old.trunks i 0) (by omega) (by rw [← add_assoc];exact p₁.prev_high)


omit p₁ in
theorem unequal_third {a b c : Fin 3} {k σ V V₀ : ℕ}
    (h : Test3 k σ V V₀ F Y a b c) (hv : V<V₀) :
    Hit (σ+(V₀-V)) (phi F (cells Y V)) := by
  have hv' : cells Y V b=cells Y V a :=
    sub_eq_zero.mp (by rw [cells,cells,← coeff_sub];exact X_pow_dvd_iff.mp h.branch.1 _ hv)
  have hn : cells Y V c-cells Y V a ≠ 0 := by
    rw [cells,cells,← coeff_sub];exact h.far.2
  rw [phi,h.center,show iso (cells Y V) b=iso (cells Y V) a from congrArg C hv',
    sub_self,mul_zero,zero_add,add_comm ((∑ i,F i)*_ : Series),show iso (cells Y V) c-iso (cells Y V) a =
      C (cells Y V c-cells Y V a) from (map_sub ..).symm,mul_comm (F c)]
  apply (h.third.by_C hn).congr
  exact Close.symm (Close.plus (dvd_mul_of_dvd_left
    (mono_dvd h.total (by have := h.small;omega)) _) _)

theorem Reversal.gap_choice : V₀-V=0 ∨ V₀-V=κ := by
  obtain ⟨a,b,c,hh⟩ := p₁.old.spacing
  rcases p₁.old.order.eq_or_lt with he|he
  · exact .inl (by omega)
  have h₀ : Test3 k σ V V₀ F (cutE _ K x) a b c :=
    ⟨hh,p₁.old.beta_lt,p₁.vector,p₁.mass,p₁.test_old⟩
  exact .inr (p₁.kern.unique (by omega) (by have := p₁.old.beta_lt;omega)
    (unequal_third h₀ he))

theorem Reversal.gap_eq : V₀-V=R₁-V₁ := by
  obtain ⟨a,b,c,hh⟩ := p₁.old.spacing
  obtain ⟨a',b',c',hh'⟩ := p₁.young.spacing
  have h₀ : Test3 k σ V V₀ F _ a b c :=
    ⟨hh,p₁.old.beta_lt,p₁.vector,p₁.mass,p₁.test_old⟩
  exact h₀.gap ⟨hh',p₁.young.beta_lt,p₁.vector,p₁.mass,p₁.test_new⟩

end StanleyM3.Cross
