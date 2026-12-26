module
public import StanleyM3.Cross.SpanPair

/-! Positions before a new segment have a common upper tree and a common denominator in the quotient formula. -/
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

theorem last_member {p q r : List RTree} (he : p++[z]=q++r) (hr : r≠[]) : z∈r := by
  induction r using List.reverseRecOn with
  | nil => contradiction
  | append_singleton r w _ =>
    rw [← List.append_assoc] at he
    have h₀ := congrArg List.getLast? he
    simp at h₀
    simp [h₀]

theorem same_cutP (hy : ∀ i,(x i).order=a) (hh : 2*j≤a) (hd : n≤a-j)
    (hs : ∀ i t,SameThrough (x i) (x t) j)
    (hp : Present (x 0) j) (hf : Flat n (cutP x)) :
    Flat n (cutP (cutAt x j)) := by
  have hv (i) : Present (x i) j := ((hs 0 i).present _ le_rfl).mp hp
  have ht (i) : Close n (cutP x i) (cutC j x i * cutP (cutAt x j) i) := by
    have he := geom_close ((remove_path (hv i)).mono (show n≤(x i).order-j by rwa [hy]))
    rw [map_mul] at he;exact he
  intro i t
  have he := (ht i).symm.trans ((hf i t).trans (ht t))
  rw [cutC,(hs i t).product_eq le_rfl (hh.trans_eq (hy i).symm)] at he
  exact he.cancel ((geom_zero (product_zero ..)).trans_ne one_ne_zero)

include f

theorem SpanPair.before_cut (hb : b<A₀) (i t : Fin 3) :
    SameThrough (cutAt x K i) (cutAt x K t) b :=
  (f.change.prior _ (f.left_mem i) _ (f.left_mem t)).mono (by omega)

theorem SpanPair.before_gap (hb : b<A₀) (hp : Present (cutAt x K 0) b) : D≤A₀-b := by
  have h₀ : Present (cutAt x K 0) A₀ := f.change.present _ (f.left_mem 0)
  obtain ⟨L,hL,_,hs⟩ := nested_positions hp h₀ hb.le (by
    rw [f.below];have := f.lower_half;omega)
  rw [cutAt,f.route_new] at hL
  have hh : L≠[] := mt (zero_iff L).mpr (by omega)
  rw [← f.size_new 0,← hs]
  exact span_le _ (last_member hL hh)

theorem SpanPair.upper_common (hb : b<A₀) (i : Fin 3) :
    cutUpper (cutAt x K) b i=cutUpper (cutAt x K) b 0 := by
  rw [cutUpper,cutUpper,upper,upper,(f.before_cut hb i 0).route_eq le_rfl
    (by rw [f.below];have := f.lower_half;omega)]

theorem SpanPair.before_flat (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    Flat k (cutC K x * cutP (cutAt (cutAt x K) b)) := by
  have h₁ (i) : Present (cutAt x K i) b := ((f.before_cut hb 0 i).present _ le_rfl).mp hp
  have h₂ (i) : Close k (cutP (cutAt x K) i)
      (cutC b (cutAt x K) 0 *cutP (cutAt (cutAt x K) b) i) := by
    have he := geom_close ((remove_path (h₁ i)).mono (show k≤(cutAt x K i).order-b by
      rw [f.below];have := f.plenty;omega))
    rw [map_mul,(f.before_cut hb i 0).product_eq le_rfl
      (by rw [f.below];have := f.lower_half;omega)] at he
    exact he
  intro i t
  have hh : Close k (cutC K x i*cutP (cutAt x K) i) (cutC K x t*cutP (cutAt x K) t) := by
    have he := geom_close (f.below_total (f.left_mem i) (f.left_mem t))
    rw [map_mul,map_mul] at he;exact he
  have hv := ((h₂ i).symm.mul_left (cutC K x i)).trans
    (hh.trans ((h₂ t).mul_left (cutC K x t)))
  rw [mul_left_comm (cutC K x i),mul_left_comm (cutC K x t)] at hv
  exact hv.cancel ((cutC_zero ..).trans_ne one_ne_zero)

theorem SpanPair.before_lower (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    Flat V (cutP (cutAt (cutAt x K) b)) :=
  ((f.before_flat hb hp).mono f.old.alpha_lt.le).cancel f.old.trunks (cutC_zero x K)

end StanleyM3.Cross
