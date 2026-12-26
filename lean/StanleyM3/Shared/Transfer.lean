module
public import StanleyM3.Shared.MarkWindow

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Direction Op Low label)
variable {S : Type} [CommRing S] (φ : Z →+* S)

def cell (A f : RTree → S) (l h : Multiset RTree) (j r : ℕ) :=
  ((board A f l-board A f h).coeff j).coeff r

theorem cell_map (A f : RTree → R) (l h : Multiset RTree) (j r : ℕ) :
    wt (cell A f l h j r) = cell (wt ∘ A) (wt ∘ f) l h j r := by
  rw [cell,cell]
  have h₁ (w : Multiset RTree) :
      wt (((board A f w).coeff j).coeff r) = ((board (wt ∘ A) (wt ∘ f) w).coeff j).coeff r := by
    change wt.toRingHom _ = _
    rw [← coeff_map]
    change ((mapRingHom wt.toRingHom) _).coeff r = _
    rw [← coeff_map,board_map]
    rfl
  simp only [coeff_sub,map_sub,h₁]

theorem cell_scale {G : S} {f f' : RTree → S} (A : RTree → S)
    (ht : ∀ x ∈ l+h, f x = G*f' x) (j r : ℕ) :
    cell A f l h j r = G^j*cell A f' l h j r := by
  have he (w : Multiset RTree) (hw : ∀ x ∈ w, x ∈ l+h) :
      (board A f w).coeff j = (C G)^j*(board A f' w).coeff j := by
    have ht' (x) (hx : x ∈ w) : (1:S[X])*C (f x) = C G*C (f' x) := by
      rw [ht x (hw x hx),one_mul,map_mul]
    simpa only [board,one_pow,one_mul] using lin_scale (fun x => C (A x)+X) ht' j
  rw [cell,coeff_sub,he l (fun z hz => by simp [hz]),he h (fun z hz => by simp [hz]),
    ← mul_sub,← map_pow,coeff_C_mul,cell,coeff_sub,coeff_sub,coeff_sub]

variable {L : ℕ} {c : ℕ → ℕ} {D : Op} {g : Data a m s k l h u}

/-- A change of marks with a common multiplier of nonzero constant
coefficient. The stated cost is the residual loss per second mark. -/
structure Window (g : Data a m s k l h u) (e : ℕ) : Prop where
  supports : ∃ (L : ℕ) (c : ℕ → ℕ) (D : Op) (B : R) (d : ℕ),
    Direction a L c D ∧ L < a ∧ Loss d D ∧ d+k=a+e ∧ layer B 0 ≠ 0 ∧
    ∀ y ∈ l+h, D y.Q = B*(label k y-label k g.base)

theorem Data.scale (g : Data a m s k l h u) (B : R) (j r : ℕ) :
    wt (cell Q (fun y => B*(label k y-label k g.base)) l h j r) =
      (wt B * C (embed g.G))^j * X^(k*j) *
      cell (atom embed) (C ∘ embed ∘ g.beta) l h j r := by
  rw [cell_map,show (wt ∘ Q) = atom embed from (funext atom_embed).symm,pow_mul,
    ← mul_pow]
  apply cell_scale
  intro x hx
  have hh := congrArg embed (g.eqn x hx)
  rw [map_sub,embed_θ,embed_θ,map_mul] at hh
  simp only [Function.comp_def]
  rw [map_mul,map_sub,show Pure k (label k x) from layer_pure ..,
    show Pure k (label k g.base) from layer_pure ..]
  rw [← sub_mul,← map_sub,hh,map_mul]
  ring

theorem Window.low (w : Window g e) (hi : i+(j+r)*a+j*e ≤ (m-1)*a+s) :
    (((grid φ g.beta l h).coeff i).coeff j).coeff r = 0 := by
  obtain ⟨L,c,D,B,d,hd,ha,hl,he,hb,hf⟩ := w.supports
  have hi' : j*d+(i+k*j+1+a*r) ≤ (m-1)*a+s+1 := by
    rw [add_mul] at hi
    have hh := congrArg (j*·) he
    rw [mul_add,mul_add,mul_comm j k] at hh
    rw [mul_comm a r]
    omega
  have hx := board_low g.toGamma hd ha hl hf hi'
  let P := cell Q (fun y => B*(label k y-label k g.base)) l h j r
  have hc : X^(i+k*j+1) ∣ wt P := X_pow_dvd_iff.mpr fun _ hn => layers_agree hx hn
  unfold P at hc
  rw [g.scale,add_right_comm,pow_add,mul_right_comm] at hc
  have he' := (mul_dvd_mul_iff_right (pow_ne_zero (k*j) (X_ne_zero (R:=R)))).mp hc
  rw [mul_comm] at he'
  have hn : ((wt B*C (embed g.G))^j).coeff 0 ≠ 0 := by
    rw [← constantCoeff_apply,map_pow,map_mul,constantCoeff_apply,constantCoeff_apply,coeff_C_zero]
    exact pow_ne_zero j (mul_ne_zero hb ((map_ne_zero_iff _ injective).mpr g.nonzero))
  apply grid_zero φ
  rw [grid_entry]
  exact X_pow_dvd_iff.mp (cancel_mod hn he') i (by omega)

end StanleyM3.Shared
