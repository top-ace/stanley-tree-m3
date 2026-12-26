module
public import StanleyM3.Four.Marks

/-! At an off-type contact the lowest power of the new increment
is one. Its quotient has no dependence on any of the auxiliary
increments. At a same-type contact the first derivatives are the
old leading difference times a zero-one indicator. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Four
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint StanleyM3.Three

variable {a s c k i j n d b r z t e w : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a 4 s c k l h u v} {P : Record q} {strong : Bool}
variable {A B F G : R} {N : ℕ → R}

open MvPolynomial (pderiv)
open HighCol (At)

structure Off (a r : ℕ) (F : R) : Prop where
  ne : clearMarks F ≠ 0
  other : ∀ i ∈ marks a r, i ≠ r → pderiv i F = 0

structure On (a r z : ℕ) (G : R) : Prop where
  zero : clearMarks G = 0
  ne : read z G ≠ 0
  first : ∀ i ∈ marks a r, i ≠ r → read i G = 0 ∨ read i G = read z G
  second : ∀ i ∈ marks a r, i ≠ r → read2 z i G = 0

theorem Off.mul (hF : Off a r F) (hG : Off a r G) : Off a r (F*G) := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero hF.ne hG.ne,fun i hi hv => ?_⟩
  rw [MvPolynomial.pderiv_mul,hF.other i hi hv,hG.other i hi hv,zero_mul,mul_zero,add_zero]

theorem Off.neg (hF : Off a r F) : Off a r (-F) := by
  refine ⟨by rw [map_neg]; exact neg_ne_zero.mpr hF.ne,fun i hi hv => ?_⟩
  rw [map_neg,hF.other i hi hv,neg_zero]

theorem Off.vanish (hF : Off a r F) (hi : i ∈ marks a r) (hv : i ≠ r) : read i F = 0 := by
  rw [Three.read,hF.other i hi hv,map_zero]

theorem Off.pair (hF : Off a r F) (hi : i ∈ marks a r) (hv : i ≠ r) : read2 z i F = 0 := by
  rw [read2,hF.other i hi hv,Three.read,map_zero,map_zero]

theorem On.combine (hF : On a r z F) (hG : Off a r G) (hz : z ∈ marks a r) (hz' : z ≠ r) :
    On a r z (-(F*G)) := by
  have hh (i) : read i (-(F*G)) = -(read i F*clearMarks G) := by
    rw [read_neg,read_mul,hF.zero,zero_mul,add_zero]
  refine ⟨by rw [map_neg,map_mul,hF.zero,zero_mul,neg_zero],
    by rw [hh]; exact neg_ne_zero.mpr (mul_ne_zero hF.ne hG.ne),?_,?_⟩
  · intro i hi hv
    rw [hh,hh]
    rcases hF.first i hi hv with h|h
    · left;rw [h,zero_mul,neg_zero]
    right;rw [h]
  intro i hi hv
  rw [read2_neg,read2_mul,hF.zero,hF.second i hi hv,hG.vanish hi hv,hG.vanish hz hz']
  ring

namespace Scene
variable (H : Scene P strong e r z)
include H

omit H in
theorem difference (q : Alpha a 4 s c k l h u v) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    entries (marks a r) y - entries (marks a r) x = free (marks a r) (y.Q-x.Q) := by
  rw [entries,HighCol.scaled,HighCol.scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,
    q.maximal _ hy,sub_sub_sub_cancel_right]

theorem other (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hF : (free (marks a r) (y.Q-x.Q)).coeff n = p r*F) (hn : n < e)
    (hi : i ∈ marks a r) (hj : i ≠ r) : pderiv i F = 0 := by
  have hh := extra_bound H.repeated hi hj
  have hg : X^e ∣ geom (pderiv i (y.Q-x.Q)) := by
    rw [map_sub,map_sub]
    exact H.middle_all hx hy hh.1 hh.2.1
  have hf : free (marks a r) (pderiv i (y.Q-x.Q)) = base encode (pderiv i (y.Q-x.Q)) := by
    rw [free,← ray_one,ray_const (pay_zero _ _ _),eval_C]
    intro j hj
    have := H.band.bounded _ hj
    rw [map_sub,map_sub,quadratic_zero (q.maximal _ hy) (by omega) hh.2.1,
      quadratic_zero (q.maximal _ hx) (by omega) hh.2.1,sub_self,map_zero]
  have he := congrArg (pderiv i) hF
  rw [free_pd hi (H.band.above hi),hf,X_pow_dvd_iff.mp (encode_order hg) _ hn,
    MvPolynomial.pderiv_mul,show pderiv i (p r) = 0 from MvPolynomial.pderiv_X_of_ne hj.symm,
    zero_mul,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (MvPolynomial.X_ne_zero _)

theorem off (hx : x ∈ l+h) (hy : y ∈ l+h) (hne : P.new e x ≠ P.new e y) :
    ∃ n F, 0 < n ∧ n+2 ≤ e ∧ Off a r F ∧
      At (entries (marks a r) y-entries (marks a r) x) n (p r*F) := by
  obtain ⟨n,hn,hne',hc,hd⟩ := H.next.contact_pos H.trail H.room.outer hx hy
    (mt (H.next.label_iff H.trail H.room.outer hx hy).mp hne.symm)
  have hn' : n < e := by omega
  obtain ⟨F,hF⟩ := factor_at r (mono_dvd (H.erase_close hx hy) hn')
  rw [difference (r := r) q hx hy]
  refine ⟨n,F,hn,by omega,⟨?_,fun _ hi hj => H.other hx hy hF hn' hi hj⟩,?_,hF⟩
  · have he := read_free (fun _ => H.band.above) H.band.mem (y.Q-x.Q) n
    rw [hF,read_mul,read_p,ite_eq_left rfl,one_mul,clear_high H.band.big,zero_mul,add_zero,
      slice,map_sub,map_sub] at he
    change clearMarks F = (deriv r y - deriv r x).coeff n at he
    rw [he,H.subsequent hx,H.subsequent hy,
      (B_difference H.trail H.room H.next.bounded hx hy).coeff hn',
      left_edge _ _ hc,Record.L,path_zero,one_mul]
    exact hd
  refine H.free_close hx hy (hn'.trans_le (H.next.bounded.trans H.trail.geo_lt.le)).le ?_
    (corr_quad H.trail H.room H.next.bounded hx hy hn'.le hc)
  intro i hi
  by_cases hj : i=r
  · rw [hj,H.subsequent hx,H.subsequent hy]
    exact ((B_difference H.trail H.room H.next.bounded hx hy).mono hn'.le).dvd
      (dvd_mul_of_dvd_right hc _)
  have hv := extra_bound H.repeated hi hj
  exact (H.middle_all hx hy hv.1 hv.2.1).mono hn'.le

theorem on (ht : Touch P x y n) (he : P.new e y = P.new e x) :
    ∃ F, On a r z F ∧ At (entries (marks a r) y-entries (marks a r) x) n F := by
  have hx := ht.left
  have hy := ht.right
  have hs : P.corrected e y = P.corrected e x :=
    curve_inj ((H.next.label_iff H.trail H.room.outer hx hy).mpr he)
  let F := (free (marks a r) (y.Q-x.Q)).coeff n
  have hh (i : ℕ) (hi : i ∈ marks a r) : read i F = (deriv i y - deriv i x).coeff n := by
    rw [show F = _ from rfl,read_free (fun _ => H.band.above) hi,slice,map_sub,map_sub]
    rfl
  have hz : read z F = (P.slope y-P.slope x).coeff n := by
    rw [hh z H.band.prev,H.prev hx,H.prev hy]
  rw [difference (r := r) q hx hy]
  refine ⟨F,⟨?_,hz.trans_ne ht.hit,?_,?_⟩,?_,rfl⟩
  · unfold F
    rw [clear_coeff (fun _ => H.band.above),map_sub]
    exact X_pow_dvd_iff.mp (geom_close
      (q.failure.prefix.qagree q.toPair (by have := q.half;omega) hy hx)) _ (ht.bound H.trail)
  · intro i hi hj
    have h := extra_bound H.repeated hi hj
    have hb := mark_bit_choice (x := x) (i := a-i) (by rw [q.maximal _ hx];omega)
    rw [markAt,E_eq (q.maximal _ hx),Nat.sub_sub_self h.2.1] at hb
    rw [hh i hi,hz]
    rcases H.middle_head ht h.1 h.2.1 with h'|h'
    · rw [h']
      rcases hb with hb|hb <;> simp [deriv,hb]
    exact .inl h'
  · intro i hi _
    have := H.band.bounded _ hi
    have := H.band.high
    unfold F
    rw [read2_free (fun _ => H.band.above) H.band.prev hi,slice,map_sub,map_sub,
      quadratic_zero (q.maximal _ hy) (by omega) (H.band.bounded _ hi).2,
      quadratic_zero (q.maximal _ hx) (by omega) (H.band.bounded _ hi).2,sub_self,map_zero,coeff_zero]
  refine H.free_close hx hy (ht.bound H.trail).le ?_
    (by rw [quad_eq H.trail H.room H.next.bounded hx hy hs]; exact Close.refl ..)
  intro i hi
  by_cases hj : i=r
  · rw [hj,H.subsequent hx,H.subsequent hy]
    exact ht.B_close H.trail H.room hs
  have hv := extra_bound H.repeated hi hj
  exact H.middle_old ht hv.1 hv.2.1

end Scene
end StanleyM3.Four
