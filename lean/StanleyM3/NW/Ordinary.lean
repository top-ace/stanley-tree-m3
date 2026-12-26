module
public import StanleyM3.NW.Palette

/-! ## The ordinary chromatic symmetric function

This definition uses positive integers as colours and a formal series in
countably many variables. Each coefficient counts all proper colourings
with that exponent vector, a finite set by `finite_fiber`. -/
@[expose] public section
noncomputable section
namespace StanleyM3.NW
open SimpleGraph Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

def ordinaryX (G : SimpleGraph V) : MvPowerSeries ℕ+ ℚ :=
  fun d => ↑(Nat.card (Fiber G d))

theorem ordinaryX_coeff (G : SimpleGraph V) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (ordinaryX G) = (Nat.card (Fiber G d) : ℚ) := rfl

theorem ordinaryX_symm (G : SimpleGraph V) (f : ℕ+ ↪ ℕ+) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.embDomain f d) (ordinaryX G) =
      MvPowerSeries.coeff d (ordinaryX G) := by
  rw [ordinaryX_coeff,ordinaryX_coeff,Nat.card_congr (fiberEquiv G f d)]

theorem ordinaryX_palette (G : SimpleGraph V) {k : ℕ} (f : Fin k ↪ ℕ+) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.embDomain f d) (ordinaryX G) = (X G k).coeff d := by
  rw [coeff_X_fiber,ordinaryX_coeff,Nat.card_congr (fiberEquiv G f d)]

def palette (k : ℕ) : Fin k ↪ ℕ+ :=
  ⟨fun i => ⟨i.val+1,Nat.succ_pos _⟩,fun _ _ h => Fin.ext (Nat.succ.inj (congrArg PNat.val h))⟩


theorem ordinaryX_eq_iff_X_eq : ordinaryX G = ordinaryX H ↔ X G = X H := by
  constructor
  · intro he
    funext k
    ext d
    rw [← ordinaryX_palette G (palette k),← ordinaryX_palette H (palette k),he]
  intro he
  apply MvPowerSeries.ext
  intro d
  obtain ⟨k,f,d',hd⟩ := finite_palette d
  rw [← hd,ordinaryX_palette,ordinaryX_palette,he]

theorem ordinaryX_eq_iff_cutU_eq_of_isAcyclic (hG : G.IsAcyclic) (hH : H.IsAcyclic) :
    ordinaryX G = ordinaryX H ↔ Cuts.cutU G = Cuts.cutU H :=
  ordinaryX_eq_iff_X_eq.trans (X_eq_iff_cutU_eq_of_isAcyclic hG hH)

theorem ordinaryX_eq_iff_cutU_eq (hG : G.IsTree) (hH : H.IsTree) :
    ordinaryX G = ordinaryX H ↔ Cuts.cutU G = Cuts.cutU H :=
  ordinaryX_eq_iff_X_eq.trans (X_eq_iff_cutU_eq hG hH)


theorem X_eq_of_iso (f : G ≃g H) : X G = X H := by
  funext k
  rw [X_apply,X_apply,← Equiv.sum_comp (coloringCongr f (Equiv.refl (Fin k)))]
  apply sum_congr rfl
  intro c _
  rw [← Equiv.prod_comp f.toEquiv
    (fun w => MvPolynomial.X ((coloringCongr f (Equiv.refl (Fin k)) c) w) :
      W → MvPolynomial (Fin k) ℚ)]
  refine prod_congr rfl fun v _ => ?_
  change MvPolynomial.X (c v) = MvPolynomial.X (c (f.symm (f v)))
  rw [f.symm_apply_apply]

theorem ordinaryX_eq_of_iso (f : G ≃g H) : ordinaryX G = ordinaryX H :=
  ordinaryX_eq_iff_X_eq.mpr (X_eq_of_iso f)

end StanleyM3.NW
