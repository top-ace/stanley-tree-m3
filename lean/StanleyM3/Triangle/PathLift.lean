module
public import StanleyM3.Triangle.Host

@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e g b z : ℕ} {l h u v T : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {P : Record q} {strong : Bool}
variable (tr : Trail q strong P)

theorem Host.congr {D D' : RTree → RTree} (h : Host T n r j D)
    (he : ∀ x∈T,D' x=D x) : Host T n r j D' :=
  ⟨h.left.congr (fun x hx => by rw [he x hx]),h.right.congr (fun x hx => by rw [he x hx]),
   h.mixed.congr (fun x hx => by rw [he x hx])⟩

include tr

theorem path_lift (hr : P.b<r) (hj : r≤j) (ha : j≤a-P.b)
    (hn : n ≤ P.geo) (hb : b ≤ P.b) (hx : x∈l+h) (hp : Present x b)
    (ht : Host (l+h) n r j (fun z => Path.lower z b)) :
    Host (l+h) n r j id := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h₀ : b=0
    · exact ht.congr fun t _ => by rw [h₀,lower_zero];rfl
    obtain ⟨c',hc⟩ := previous hp (Nat.pos_of_ne_zero h₀)
    have he := hc.2.2.1
    have hh := P.half
    have hv : c' ≤ P.b-P.d := le_of_not_gt fun hg =>
      (P.cut _ hx).2.2.2 c' hg (he.trans_le hb) hc.1
    have hc' (z) (hz : z∈l+h) := q.table.consecutive q.maximal (by omega) hx hz hc
    have hl (z) (hz : z∈l+h) := lastSeg_eq (hc' z hz) (by rw [q.maximal _ hz];omega)
    have hw : Step (l+h) n r j (a-b) (b-c') (fun z => Path.lower z b) (lastSeg b) := by
      have := P.geo_lt
      have := P.size
      refine ⟨?_,fun z hz => (hl z hz).2.2.1,by omega,hj,by omega,by omega,x,?_⟩
      · intro z hz
        have hu := (hc' z hz).2.1.add_order.trans (q.maximal _ hz)
        omega
      intro z hz
      exact (local_frame tr hx hz hb hc).symm.mono hn
    exact ih c' he (by omega) hc.1 ((hw.lift ht).congr fun z hz => (hl z hz).2.1)


theorem through_deriv (hr : P.b<r) (hr' : r≤a-P.b) (hn : n≤P.geo) :
    Through (l+h) r n (fun z => deriv r (Path.lower z P.b)) := by
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y∈l+h := Multiset.mem_add.mpr (.inl hy)
  apply Through.cancel (Z:=P.L y) _ (path_zero y P.b)
  apply (Through.base (l+h) r n).change
  intro x hx
  let i := a-P.b-r
  have he : a-(P.b+i)=r := by unfold i;omega
  have hv := P.transfer_geom hx (e:=i) (by unfold i;omega)
  rw [Record.B,markAt,E_eq (q.maximal _ hx),← local_deriv P hx,he] at hv
  have hc : Close n (P.L y) (P.L x) := (P.current tr.prior hy' hx).product.mono hn
  exact (hc.mul_right _).trans (hv.symm.mono (by have := P.geo_lt;omega))

theorem through_mix (hr : P.b<r) (hj : r≤j) (ha : j≤a-P.b) (hn : n ≤ P.geo)
    (hm : a-P.b < r+j)
    (hs : r<j → ∀ x∈l+h, ∀ y∈l+h,
      Close n (deriv j (Path.lower x P.b)) (deriv j (Path.lower y P.b))) :
    Through (l+h) r n (Disjoint.mix r j) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x∈l+h := Multiset.mem_add.mpr (.inl hx)
  have h₁ := through_deriv tr hr (hj.trans ha) hn
  have hh : Host (l+h) n r j (fun z => Path.lower z P.b) := by
    refine ⟨h₁,?_,?_⟩
    · rcases hj.eq_or_lt with rfl|hlt
      · exact h₁
      exact Through.common (hs hlt)
    apply Through.common
    intro x hx y hy
    rw [Disjoint.mix,Disjoint.mix,quadratic_zero (P.lower_order hx) hm (hj.trans ha),
      quadratic_zero (P.lower_order hy) hm (hj.trans ha)]
    exact Close.refl ..
  exact (path_lift tr hr hj ha hn le_rfl hx' (P.present hx') hh).mixed

end StanleyM3.Triangle
