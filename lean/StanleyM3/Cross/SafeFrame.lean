module
public import StanleyM3.Cross.SafePath

/-! A recorded segment inherits the coefficient relations through its own degree. -/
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

theorem Safe.through (h : Safe B₀ V (min n d) Y)
    (hd : ∀ i,(Y i).natDegree<d) (hb : ∀ i,(B₀ i).natDegree≤0) :
    Safe B₀ V n Y := by
  refine ⟨h.flat,?_⟩
  rcases le_total n d with hn|hn
  · simpa only [min_eq_left hn] using h.silent
  have hi := h.silent
  rw [min_eq_right hn] at hi
  have hh := degree_sum (n:=d-1) hb (fun i => Nat.le_sub_one_of_lt (hd i))
  rw [low_degree hi (hh.trans_lt (by have := hd 0;omega))]
  exact dvd_zero _

theorem Safe.constant_cancel (h : Safe B₀ V n (fun i => A*Y i)) (ha : A.coeff 0=1) :
    Safe B₀ V n Y := by
  have he := h.silent
  rw [dot_scale] at he
  exact ⟨fun i j => (h.flat i j).cancel (ha.trans_ne one_ne_zero),unit_cancel ha he⟩

variable (f : Record a 3 s c k w H K d₀ h₀ l h u v x y W₀ P₀)
variable (g₀ : Stage a k K d₀ h₀ α β x)
include f g₀

theorem Stage.segment_safe (hv : V≤α) (hs : X^(min n d₀) ∣ sigma0 F σ (cutE a K x)) :
    Safe (pi0 F σ) V n (cutP W₀) := by
  have he : Safe (pi0 F σ) V (min n d₀) (cutE a K x) :=
    ⟨(show Flat α (cutE a K x) from g₀.contact).mono hv,hs⟩
  let A := geom (off (P₀ 0))
  have hc (i : Fin 3) : Close d₀ (cutE a K x i) (A*cutP W₀ i) := by
    have ht := geom_close ((f.first (f.left_mem i)).trans (f.local_base 0 i))
    rw [map_mul] at ht
    exact ht
  have hh := hv.trans (g₀.order.trans g₀.high.le)
  have hp := he.transfer (Z:=fun i => A*cutP W₀ i)
    (fun i => (hc i).mono hh) (fun i => (hc i).mono (min_le_right ..))
  apply (hp.constant_cancel (geom_zero (off_zero _))).through
  · intro i
    exact (cutP_bound (f.size i)).trans_lt (by have := g₀.high;omega)
  intro i
  simp [pi0,iso]

theorem Stage.mark_safe (hv : V≤α) (hn : n≤2*V) (ht : ∑ i,pi0 F σ i=0)
    (hs : X^(min n d₀) ∣ sigma0 F σ (cutE a K x))
    (hf : SafePath (pi0 F σ) V n P₀) (hp : Safe (pi0 F σ) V n (cutP x)) :
    X^n ∣ sigma0 F σ (cutE a K x) := by
  have hm := g₀.segment_safe f hv hs
  have hh := hf.append (SafePath.cons f.size hm SafePath.nil)
  have h₁ (i) : span (P₀ i++[W₀ i])=K := by
    rw [← f.route_J];exact (f.present_J _ (f.left_mem i)).spec.1
  have h₂ (i) : x i=plug (P₀ i++[W₀ i]) (lower (x i) K) := by
    rw [← f.route_J];exact (f.present_J _ (f.left_mem i)).spec.2.symm
  exact (hh.mark ht hn f.left_order h₁ f.half_J h₂ hp).silent

end StanleyM3.Cross
