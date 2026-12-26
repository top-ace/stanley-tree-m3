module
public import StanleyM3.Cross.Opposite

/-! At distance zero the terminal term is isolated from all intermediate positions. -/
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
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)
variable (hf : First3 σ F) (ht : X^(σ+2*k) ∣ ∑ i,F i)
variable (hm : Hit (σ+(V₁+R₁)) (dot3 F (cutC (K+A₀) x)))
variable (he : X^(σ+k+V₁) ∣ dot3 F (cutE a (K+A₀) x))

theorem isolate_ends {f : ℕ → Series} (hi : 0 < i) (hs : X^n ∣ ∑ b ∈ range (i+1),f b)
    (hm : ∀ b,0 < b → b < i → X^n ∣ f b) : Close n (f 0) (-f i) := by
  rw [Close,sub_neg_eq_add]
  rw [sum_range_succ,← add_sum_erase _ _ (mem_range.mpr hi),add_right_comm] at hs
  exact (dvd_add_left (dvd_sum fun b hb =>
    hm b (Nat.pos_of_ne_zero (mem_erase.mp hb).1) (mem_range.mp (mem_erase.mp hb).2))).mp hs

theorem zero_neg_congr (hh : Close n A (-B)) (ht : Close n B C') : Close n A (-C') := by
  apply hh.trans
  rw [Close,neg_sub_neg]
  exact ht.symm

include f hf ht hm he

theorem SpanPair.first_value :
    Close (σ+(V₁+R₁)+1) (dot3 F (slice x K A₀ 0)) (-dot3 F (cutC (K+A₀) x)) := by
  have hk := known_zero f.record
  have hp : 0<H-g := by have := f.gain_bound;omega
  have hv := f.young.beta_lt
  have hA := f.distance
  have hw := (f.dot_sliced hp hk hf.low).symm.dvd (mono_dvd he
    (by omega : σ+(V₁+R₁)+1≤σ+k+V₁))
  have h₀ := f.after_value hp hk hf ht hm (le_rfl : 0≤0) (f.fore 0)
  rw [ite_eq_left rfl,Nat.add_zero] at h₀
  apply zero_neg_congr _ h₀
  apply isolate_ends hA hw
  intro b hb hb'
  have hh := f.short.trans f.old.bound
  exact f.before_void (n:=0) hf ht hb' (by omega)

theorem SpanPair.equal_step : A₀=V := by
  refine le_antisymm (f.short.trans f.old.bound) ?_
  by_contra! hh
  have h₀ := f.before_void (n:=0) hf ht f.distance (by omega)
  have hv := f.first_value hf ht hm he
  exact hm.neg.2 (X_pow_dvd_iff.mp (hv.symm.dvd h₀) _ (Nat.lt_succ_self _))

theorem SpanPair.signal :
    Close (σ+(V₁+R₁)+1) (dot3 F (cutC (K+A₀) x)) (dot3 F (cell (cutC K x) V)) := by
  have hv := f.first_value hf ht hm he
  obtain ⟨B,hB,h₀⟩ := f.before_value (n:=0) hf f.distance (present_zero _)
  rw [show A₀+0-0=V by simpa only [Nat.add_zero,Nat.sub_zero] using f.equal_step hf ht hm he] at h₀
  have h₁ := hv.symm.trans h₀
  have h₂ := unit_cancel hB ((h₁.symm.mono (Nat.le_succ _)).dvd hm.neg.1)
  have h₃ := f.inverse_cell ht f.distance (present_zero _)
  apply neg_transfer hv
  exact (h₀.trans (left_unit h₂ hB)).trans h₃


omit f hf ht hm he in
theorem dot_first (hh : Flat n Y) (hv : Low3 σ F) (hs : X^(σ+n+1) ∣ ∑ i,F i) :
    Close (σ+n+1) (dot3 F Y) (dot3 F (cell Y n)) := by
  have hh' : Flat (n+1) (Y-cell Y n) := by
    intro i t
    apply Close.inc (hh.sub (hh.cell n) i t)
    simp only [Pi.sub_apply,coeff_sub,cell,coeff_C_mul_X_pow,ite_true,sub_self]
  rw [Close,← dot_sub,add_assoc]
  rw [add_assoc] at hs
  exact hh'.dot hs hv

theorem SpanPair.key (ho : X^(σ+k+V) ∣ dot3 F (cutE a K x)) :
    ∃ κ, V₁+R₁=V+κ ∧ 0<κ ∧ κ<V₁ ∧
      Hit (σ+κ) (phi F (cells (cutC K x) V)) := by
  have hh := hm.congr (f.signal hf ht hm he)
  have hv : V < V₁+R₁ := by
    by_contra! h
    have h₀ := f.old.alpha_lt
    have h₁ := dot_first (show Flat V (cutC K x) from f.old.trunks) hf.low
      (mono_dvd ht (by omega))
    have h₂ := dot_close hf.low f.old.leading
    have h₃ := f.old.order.trans_lt f.old.high
    have hp := ((h₁.symm.mono (by omega : σ+(V₁+R₁)+1≤σ+V+1)).dvd
      ((h₂.symm.mono (by omega)).dvd (mono_dvd ho (by omega))))
    exact hh.2 (X_pow_dvd_iff.mp hp _ (Nat.lt_succ_self _))
  have h₀ := (dot_cell_shift hh).2
  have hw := f.young.high
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  rw [show σ+(V₁+R₁)-V=σ+(V₁+R₁-V) by omega] at h₀
  exact ⟨_,by omega,by omega,by omega,h₀⟩

end StanleyM3.Cross
