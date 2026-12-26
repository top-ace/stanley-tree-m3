module
public import StanleyM3.Cross.Slices

/-! At the critical weight only two types of path terms remain. A position in the suffix contributes exactly at the endpoint. -/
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

theorem right_unit (ha : X^n ∣ A) (hb : B.coeff 0=1) : Close (n+1) (A*B) A := by
  apply Close.inc (Close.of_dvd (dvd_mul_of_dvd_left ha B) ha)
  rw [Disjoint.edge _ _ ha,hb,mul_one]

theorem left_unit (ha : X^n ∣ A) (hb : B.coeff 0=1) : Close (n+1) (B*A) A := by
  rw [mul_comm];exact right_unit ha hb

theorem dot_sum_low {ι : Type} (S : Finset ι) {Y : ι → TripleSeries}
    (h : ∀ t ∈ S,X^n ∣ dot3 F (Y t)) :
    X^n ∣ ∑ t ∈ S,dot3 F (Y t) := dvd_sum h

include f hf ht

omit ht in
theorem SpanPair.before_value (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    ∃ B : Series,B.coeff 0=1 ∧
      Close (σ+(V₁+R₁)+1) (dot3 F (slice x K (A₀+n) b))
        (B*dot3 F (cell (cutP (cutAt (cutAt x K) b)) (A₀+n-b))) := by
  let B := cutC K x 0*cutUpper (cutAt x K) b 0
  refine ⟨B,by rw [show B=_ from rfl,Obstruction.mul_0,cutC_zero,upper_zero,mul_one],?_⟩
  rw [← dot_scale]
  have he := f.before_gap hb hp
  have hv := f.young.order
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  apply Close.mono (n:=σ+(V+D)) _ (by omega)
  apply dot_close hf.low
  intro i
  rw [slice,ite_eq_left hp,f.upper_common hb i]
  exact ((f.old.trunks i 0).mul_right _).times
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)

theorem SpanPair.before_void (hb : b<A₀) (hi : A₀+n-b<V) :
    X^(σ+(V₁+R₁)+1) ∣ dot3 F (slice x K (A₀+n) b) := by
  by_cases hp : Present (cutAt x K 0) b
  · obtain ⟨B,_,he⟩ := f.before_value (n:=n) hf hb hp
    let Y := cutP (cutAt (cutAt x K) b)
    have hc : cell Y (A₀+n-b)=copyS (cell Y (A₀+n-b) 0) := by
      funext i
      unfold Y
      rw [cell,(f.before_lower hb hp).coeff hi i 0];rfl
    apply he.dvd
    change X^_ ∣ B*dot3 F (cell Y _)
    rw [hc,dot_copy]
    have hv := f.young.beta_lt
    have hu := f.young.order
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (mono_dvd ht (by omega)) _) _
  simp [slice,hp,dot3]

include hn hc hm

theorem SpanPair.after_value {t : ℕ} (hh : t≤n) (hp : Present (cutAt x K 0) (A₀+t)) :
    Close (σ+(V₁+R₁)+1) (dot3 F (slice x K (A₀+n) (A₀+t)))
      (if t=n then dot3 F (cutC (K+A₀) x) else 0) := by
  obtain ⟨A,B,ha,hb,he⟩ := f.after_slice hn hc hh hp
  have hv := f.young.order
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  have h₁ := Flat.dot (show Flat V (cutC K x) from f.old.trunks)
    (mono_dvd ht (by omega : σ+V ≤ σ+2*k)) hf.low
  have h₂ := mono_dvd (times_low h₁ hb) (by omega : σ+(V₁+R₁)+1≤σ+V+D)
  rw [he,dot_add,dot_mul,dot_mul]
  apply (Close.plus h₂ _).trans
  by_cases hi : t=n
  · rw [ite_eq_left hi]
    rw [ite_eq_left hi] at ha
    exact right_unit hm.1 ha
  rw [ite_eq_right hi,Close,sub_zero]
  rw [ite_eq_right hi] at ha
  exact times_low hm.1 (by rw [pow_one,X_dvd_iff];exact ha)

end StanleyM3.Cross
