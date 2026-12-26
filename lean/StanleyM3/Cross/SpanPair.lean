module
public import StanleyM3.Cross.LengthBound

/-! Two consecutive paired positions, with both geometric sets of contacts. -/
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

structure SpanPair (a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ : ℕ)
    (l h u v : Multiset RTree) (x y W₀ : Fin 3 → RTree) (P₀ : Fin 3 → List RTree)
    (U : Fin 3 → RTree) (T : List RTree) : Prop
    extends Pieces a 3 s c k w H K d₀ h₀ A₀ g D l h u v x y W₀ P₀ U T where
  old : Stage a k K d₀ h₀ V V₀ x
  young : Stage a k (K+A₀) D (H-g) V₁ R₁ x

def cutAt (x : Fin 3 → RTree) (j : ℕ) (i : Fin 3) := lower (x i) j

def cutUpper (x : Fin 3 → RTree) (j : ℕ) (i : Fin 3) :=
  if j=0 then (1:Series) else geom (upper (x i) j).Q

theorem short_prefix (hj : Present z j) (hb : 2*(j+i) ≤ z.order)
    (hp : Present (lower z j) i) :
    lower (lower z j) i=lower z (j+i) := by
  have hv : span (route z j++route (lower z j) i)=j+i := by
    rw [span_append,hj.spec.1,hp.spec.1]
  have he : plug (route z j++route (lower z j) i) (lower (lower z j) i)=z := by
    rw [plug_append,hp.spec.2,hj.spec.2]
  exact (identify hb hv he).2.symm

theorem append_top {L : List RTree} (hL : L≠[]) (T : List RTree) :
    upperPath (T++L)=plug T (upperPath L) := by
  induction T with
  | nil => rfl
  | cons z T ih =>
    rw [List.cons_append,upperPath,ite_eq_right (by simp [hL]),ih,plug]

theorem upper_zero (x : Fin 3 → RTree) (j : ℕ) (i : Fin 3) :
    (cutUpper x j i).coeff 0=1 := by
  rw [cutUpper]
  split
  · simp
  exact geom_zero (((truncate_Q _) _ (upper (x i) j).order_pos).trans (P_zero _))

variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)
include f

theorem SpanPair.nest : R₁<D ∧ D≤A₀ ∧ A₀≤V ∧ V<d₀ ∧ d₀≤k ∧ k≤K :=
  ⟨f.young.high,by have := f.total;omega,f.short.trans f.old.bound,
    f.old.order.trans_lt f.old.high,f.width,f.endpoint⟩

theorem SpanPair.below (i : Fin 3) : (cutAt x K i).order=a-K := f.left_below i

theorem SpanPair.known_join (i : Fin 3) :
    cutAt (cutAt x K) A₀ i=cutAt x (K+A₀) i :=
  short_prefix (f.present_J _ (f.left_mem i)) (f.next_half.le.trans_eq (f.left_order i).symm)
    (f.change.present _ (f.left_mem i))

theorem SpanPair.plenty : 2*(K+A₀)+k<a := by
  have hh := f.site.strong_room
  have hl := f.aw
  norm_num at hh
  omega

theorem SpanPair.after_room (hn : n≤H-g) :
    K<a-K-(A₀+n) ∧ 2*(A₀+n)<a-K ∧ V₁+R₁<d₀+(A₀+n) := by
  have hp := f.plenty
  have hv := f.young.bound
  have hu := f.young.order
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  omega

theorem SpanPair.current (i : Fin 3) :
    cutC (K+A₀) x i=cutC K x i * (geom (off T)*cutP U i) := by
  rw [cutC,product,f.route_join,join,off_append,off_append,off,off,mul_one,
    map_mul,map_mul,mul_assoc]
  rfl

end StanleyM3.Cross
