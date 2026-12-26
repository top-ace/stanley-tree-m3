module
public import StanleyM3.Cross.MismatchGap

/-! Earlier columns stay paired. In the delayed case every diagonal also has order greater than three times k. -/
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
variable (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P)

include p₀

theorem Mismatch.paired_before (hb : b<J+δ) (i : Fin 3) :
    slope (a-b) (x i)=slope (a-b) (y i) := by
  have hh := p₀.half_J
  have hv := p₀.limit i
  by_cases he : b ≤ J
  · have hs := slope_agree ((p₀.same_J i).mono he) (by rw [p₀.left_order];omega)
      (p₀.diagonal_low i)
    rw [E_eq (p₀.left_order i),E_eq (p₀.right_order i)] at hs
    exact hs.eq_of_bound ((slope_bound (p₀.left_order i) _).trans_lt (by omega))
      ((slope_bound (p₀.right_order i) _).trans_lt (by omega))
  have h₀ := p₀.reaches.smaller_reach (show 0<b-J by omega) (by omega)
  have ht := (p₀.prior _ (p₀.left_mem i) _ (p₀.right_mem i)).mono (show b-J≤δ-1 by omega)
  rw [show a-b=a-J-(b-J) by omega]
  exact h₀.matched_eq i ht (by omega)

theorem Mismatch.same_E (hb : b<J+δ) : cutE a b x=cutE a b y := by
  funext i;rw [cutE,cutE,p₀.paired_before hb]

theorem Mismatch.same_B (hb : b<J+δ) : cutB a (J+δ) b x=cutB a (J+δ) b y := by
  funext i
  rw [cutB,cutB,slope,slope,MvPolynomial.pderiv_comm (a-b) _ (x i).Q,
    MvPolynomial.pderiv_comm (a-b) _ (y i).Q,
    show pderiv (a-b) (x i).Q=pderiv (a-b) (y i).Q from p₀.paired_before hb i]

theorem Mismatch.clear_B (hb : b ≤ J) : cutB a (J+δ) b x=0 := by
  funext i
  have hv := p₀.beyond
  have hh := (slope_bound (p₀.left_order i) (a-(J+δ))).trans_lt (show a-(a-(J+δ))<a-b by omega)
  rw [cutB,Connected.pderiv_of_degree hh,map_zero];rfl

theorem Mismatch.late_diag (hk : k<J) (i : Fin 3) : 3*k<orders x y i := by
  have hp := p₀.history.resolve_left (fun h => hk.ne h.1.symm)
  have hw := p₀.site.room_extra
  have he := p₀.site.weights i
  have hl : ∑ t ∈ univ.erase i,(heights k x i t-(H-e)) ≤ 2*d := by
    calc
      _ ≤ ∑ _ ∈ univ.erase i,d :=
        sum_le_sum fun t ht => (p₀.contact_lt_d (mem_erase.mp ht).1.symm).le
      _ = _ := by simp
  norm_num at hw
  omega

theorem Mismatch.delay (h : k<J) : d ≤ H ∧ k+d ≤ J :=
  p₀.history.resolve_left (fun he => h.ne he.1.symm)

theorem Mismatch.q_low (hq : ∀ i,q ≤ orders x y i) :
    Low3 q (cutQ x-cutQ y) := by
  intro i
  rw [Pi.sub_apply,cutQ,cutQ,← map_sub]
  exact geom_low ((p₀.diagonal i).1.mono (hq i))

theorem Mismatch.jump_degree (i : Fin 3) :
    (gapE a (J+δ) x y i).natDegree≤J+δ :=
  (natDegree_sub_le ..).trans (max_le (cutE_bound (p₀.left_order i) _)
    (cutE_bound (p₀.right_order i) _))

theorem Mismatch.short_delta : δ<k := p₀.short.trans_lt (p₀.reduced.trans_lt p₀.hlt)

theorem Mismatch.leading_jump (h : k<J) (i : Fin 3) :
    gapE a (J+δ) x y i=cutC J x i*gapJ J δ x y i := by
  have hh (t : Fin 3) : J+δ<orders x y t := by
    have he := p₀.delay h
    have hv := p₀.site.weights t
    have hw := p₀.site.room_extra
    have hl : ∑ i ∈ univ.erase t,(heights k x t i-(H-e)) ≤ 2*d := by
      calc
        _ ≤ ∑ _ ∈ univ.erase t,d :=
          sum_le_sum fun i hi => (p₀.contact_lt_d (mem_erase.mp hi).1.symm).le
        _ = _ := by simp
    norm_num at hw
    have := p₀.width
    have := p₀.short_delta
    omega
  rw [p₀.unpaired,cutP,cutP,← map_sub,geom_coeff,
    layers_agree (agree_sub.mpr (p₀.diagonal_low i)) (hh i),map_zero,map_zero,zero_mul,add_zero]

end StanleyM3.Cross
