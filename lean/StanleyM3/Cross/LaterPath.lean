module
public import StanleyM3.Cross.UpperBlock

/-! Passage to a common suffix after the varying segment. -/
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

include f

theorem SpanPair.fore (i : Fin 3) : Present (cutAt x K i) A₀ :=
  f.change.present _ (f.left_mem i)

theorem SpanPair.foot : cutAt (cutAt x K) A₀=cutAt x (K+A₀) :=
  funext f.known_join

theorem SpanPair.path_width : 3*(H-g)<a-(K+A₀) := by
  have := f.young.bound
  have := f.young.order
  have := f.young.high
  have := f.plenty
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  omega

theorem SpanPair.lower_E : Flat (H-g) (cutP (cutAt x (K+A₀))) :=
  fun i t => geom_close (f.record.below_common (f.left_mem i) (f.left_mem t))

include hn

theorem SpanPair.later_iff (ht : t≤n) (i : Fin 3) :
    Present (cutAt (cutAt x K) A₀ i) t ↔ Present (cutAt x K i) (A₀+t) :=
  present_shift (f.fore i) (by rw [f.below];have := (f.after_room hn.le).2.1;omega)

include hc

omit hn in
theorem SpanPair.known_tail (ht : t≤n) (i j : Fin 3) :
    SameThrough (cutAt (cutAt x K) A₀ i) (cutAt (cutAt x K) A₀ j) t := by
  rw [f.foot]
  exact (hc _ (f.left_mem i) _ (f.left_mem j)).mono ht

theorem SpanPair.later_present (hb : b≤A₀+n) (i t : Fin 3) :
    Present (cutAt x K i) b ↔ Present (cutAt x K t) b := by
  rcases lt_or_ge b A₀ with hh|hh
  · exact (f.before_cut hh i t).present _ le_rfl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  have hj : j≤n := by omega
  rw [← f.later_iff hn hj,← f.later_iff hn hj]
  exact (f.known_tail hc hj i t).present _ le_rfl

theorem SpanPair.later_lower (ht : t≤n) (hp : Present (cutAt x K 0) (A₀+t)) :
    Flat (H-g) (cutP (cutAt (cutAt x K) (A₀+t))) := by
  have hh := (f.after_room hn.le).2.1
  have h₁ (i : Fin 3) : Present (cutAt (cutAt x K) A₀ i) t :=
    (f.later_iff hn ht i).mpr ((f.later_present hn hc (by omega : A₀+t≤A₀+n) 0 i).mp hp)
  have he : cutAt (cutAt x K) (A₀+t)=cutAt (cutAt (cutAt x K) A₀) t := by
    funext i
    exact (short_prefix (f.fore i) (by rw [f.below];omega) (h₁ i)).symm
  have hv := f.path_width
  rw [he]
  apply same_cutP (a:=a-(K+A₀)) _ (by omega) (by omega) (f.known_tail hc ht) (h₁ 0)
  · rw [f.foot];exact f.lower_E
  rw [f.foot];exact f.record.left_below

theorem SpanPair.later_upper (ht : t≤n) (hp : Present (cutAt x K 0) (A₀+t)) :
    ∃ A B : Series,A.coeff 0=1 ∧ X^D ∣ B ∧ ∀ i,
      cutC K x i * cutUpper (cutAt x K) (A₀+t) i =
        cutC (K+A₀) x i * A+cutC K x i*B := by
  have hh := (f.after_room hn.le).2.1
  have h₁ (i : Fin 3) : Present (cutAt (cutAt x K) A₀ i) t :=
    (f.later_iff hn ht i).mpr ((f.later_present hn hc (by omega : A₀+t≤A₀+n) 0 i).mp hp)
  let L := route (cutAt (cutAt x K) A₀ 0) t
  obtain ⟨A,B,hA,hB,h₀⟩ := upper_block T f.size_new L
  refine ⟨A,B,hA,hB,?_⟩
  intro i
  have he : route (cutAt (cutAt x K) A₀ i) t=L :=
    (f.known_tail hc ht i 0).route_eq le_rfl (by
      rw [f.foot]
      change 2*t ≤ (lower (x i) (K+A₀)).order
      rw [f.record.left_below];have := f.path_width;omega)
  have hs := upper_between (f.fore i) (h₁ i) (by rw [f.below];omega)
  change route (lower (cutAt x K i) A₀) t=L at he
  rw [show route (cutAt x K i) A₀=T++[U i] from f.route_new i,he] at hs
  rw [cutUpper,ite_eq_right (by have := f.distance;omega),hs,h₀,f.current]
  ring

end StanleyM3.Cross
