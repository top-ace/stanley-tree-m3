module
public import StanleyM3.FiveDetails.Omitted

/-! The junction alternative for arbitrary homogeneous row weights. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}
open Gamma (contraction weights)
open StanleyM3.Path (plug span)
variable {W : Fin m → R}

theorem weighted_path (hp : ∀ i,Pure e (W i)) (hx : ∀ i,(x i).order=d)
    (hy : ∀ i,(y i).order=d) (hr : 0<r) (hd : r<d) (hq : q≤d)
    (he : ∀ i,Agree q (y i).P (x i).P) (P : List RTree)
    (hs : span P≤r) (hl : span P+d-r≤q)
    (hh : Agree (d-r+e) (contraction (plug P ∘ x) (plug P ∘ y) W (slope r)) 0) :
    contraction (plug P ∘ x) (plug P ∘ y) W (dP r)=0 := by
  have ho (L : Fin m → RTree) (hL : ∀ i,(L i).order=d) (L' : List RTree) (i : Fin m) :
      ((plug L' ∘ L) i).order=span L'+d := by rw [Function.comp_apply,Path.order_plug,hL]
  induction P with
  | nil =>
    change contraction x y W (dP r)=0
    exact weighted_exact hp hx hy hd ((weighted_omits hp hx hy hr hd.le).symm.trans hh)
  | cons t P ih =>
    have ht := t.order_pos
    have hp₁ := weighted_omits hp (ho x hx (t::P)) (ho y hy (t::P)) hr (by omega)
    have h₁ := (hp₁.symm.mono (show d-r+e≤span (t::P)+d-r+e by omega)).trans hh
    rw [Path.span] at hs hl
    rw [link_dP t P (by omega)] at h₁ ⊢
    have ha := Cross.cancel_weight (n:=d-r+e) (starts_zero.mpr ((P_zero t).trans_ne
      one_ne_zero)) h₁
    have hb := ih (by omega) (by omega) ha
    rw [weighted_rejoin hp (ho x hx P) (ho y hy P) hr (by omega),hb,
      show complete (span P+d-r+e) 0=0 by simp [complete,layer],add_zero,add_zero]
    apply mul_eq_zero_of_left
    apply sum_eq_zero
    intro i _
    have hv := (Path.same_prefix P ((hy i).trans (hx i).symm) (hq.trans_eq (hy i).symm)).mpr (he i)
    rw [label,label,Function.comp_apply,Function.comp_apply,hv _ (by omega),sub_self,zero_mul]

variable (p : Point g x y q w j)
include p

theorem Point.junction (hp : ∀ i,Pure e (W i))
    (he : Agree (j-k+e) (contraction x y W (slope (a-j))) 0) :
    contraction x y W (slope (a-j))=contraction x y W (label j) := by
  let sg := g.onepair.2.1
  let X₀ := fun i => Path.lower (x i) k
  let Y₀ := fun i => Path.lower (y i) k
  let P := Path.route g.base k
  have hP : span P=k := sg.present.spec.1
  have hx : ∀ i,(X₀ i).order=a-k := fun i => sg.size (p.inL i)
  have hy : ∀ i,(Y₀ i).order=a-k := fun i => sg.size (p.inR i)
  have hL : plug P ∘ X₀=x := funext fun i => sg.lift (p.inL i)
  have hR : plug P ∘ Y₀=y := funext fun i => sg.lift (p.inR i)
  have ht : q≤a-k := p.before.le.trans (p.clearance sg).le
  have hv (i) : Agree q (Y₀ i).P (X₀ i).P := by
    apply (Path.same_prefix P ((hy i).trans (hx i).symm) (ht.trans_eq (hy i).symm)).mp
    rw [show plug P (Y₀ i)=y i from congrFun hR i,show plug P (X₀ i)=x i from congrFun hL i]
    exact agree_sub.mp (p.diagP i).1
  have hs := p.high_mark
  have hj := p.after
  have hu := p.through
  have hh := weighted_path hp hx hy (r:=a-j) (by omega) (by omega) ht hv P (by omega)
    (by omega) (by rw [hL,hR,show a-k-(a-j)=j-k by omega];exact he)
  rw [hL,hR] at hh
  rw [weighted_rejoin hp p.left_order p.right_order (by omega) (by omega),hh,
    show a-(a-j)=j by omega,show complete (j+e) 0=0 by simp [complete,layer],add_zero,add_zero]

end StanleyM3.FiveDetails
