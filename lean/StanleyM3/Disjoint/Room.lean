module
public import StanleyM3.Disjoint.Extract

/-! Earlier completion. Differentiating before the geometric
specialization isolates a single possible completion, including the
endpoint where the last mark is repeated. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_pow pderiv_X_of_ne)
variable {a m n i j s c k w b : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}
variable {S : Finset ℕ} {F : R} {f : ℚ[X]}

theorem Earlier.above (he : Earlier a b S) (hh : 2*b<a) (hp : 0<b) :
    ∀ i ∈ S, 1 < i := fun i hi => by have := he.high _ hi; omega

theorem Earlier.single (a b : ℕ) : Earlier a b {a-b} :=
  ⟨by simp,by intro i hi; rw [mem_singleton.mp hi]; exact ⟨le_rfl,Nat.sub_le _ _⟩⟩

theorem Earlier.pair (hi : a-b ≤ i) (hi' : i ≤ a) : Earlier a b {i,a-b} := by
  refine ⟨by simp,fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl|hj
  · exact ⟨hi,hi'⟩
  rw [mem_singleton.mp hj]
  exact ⟨le_rfl,Nat.sub_le _ _⟩

theorem pd_mixed_extract (he : Earlier a b S) (hh : 2*b<a) (hp : 0<b)
    (hi : i ∈ S) (F : R) (m j : ℕ) :
    (geom (pderiv i (pd (a-b) m F))).coeff j =
      clearMarks (pderiv i (pd (a-b) m ((free S F).coeff j))) := by
  have hu := he.above hh hp
  rw [free_pd_iter he.mem (hu _ he.mem),free_pd hi (hu _ hi),clear_coeff hu]

theorem mixed_completion (hz : complete n F = 0) (hb : 0 < b) (hi : 0 < i)
    (he : n = m*b+i+w) :
    m • layer (pderiv i (pd b (m-1) F)) w + (layer (pd b m F) w +
      complete w (pderiv i (pd b m F))) = 0 := by
  have ht := congrArg (fun G => pderiv i (pd b m G)) hz
  rw [pd_complete F hb (by omega),map_add,map_nsmul,Connected.pderiv_layer,
    ite_eq_left (by omega),Connected.pderiv_complete _ hi (by omega),
    show n-m*b-i=w by omega,pd_zero_poly,map_zero] at ht
  exact ht

theorem early_complete (h : X^w ∣ geom F) : geom (complete w F) = 0 := by
  rw [geo_complete,sum_eq_zero (fun i hi => X_pow_dvd_iff.mp h _ (mem_range.mp hi)),
    mul_zero,map_zero,zero_mul]

namespace Row
variable (hr : Row r x w f)
include hr

theorem form (he : Earlier a r.b S) :
    (free S (delta l h u v)).coeff w =
      p (a-r.b)^m * (-(stamp w f * (free S (forest v)).coeff 0)) := by
  rw [hr.value he]; ring

theorem main :
    (geom (pd (a-r.b) m (delta l h u v))).coeff w = -(m.factorial:ℚ[X])*f := by
  let S := ({a-r.b} : Finset ℕ)
  have hs : Earlier a r.b S := Earlier.single ..
  have hp := hs.above r.half r.b_pos
  rw [← clear_coeff hp,← free_pd_iter hs.mem (hp _ hs.mem),hr.form hs,clear_pd (hp _ hs.mem),
    map_neg,map_mul,clear_stamp,clear_coeff hp,geom_zero (forest_bound _).2]
  ring

theorem nonzero : (geom (pd (a-r.b) m (delta l h u v))).coeff w ≠ 0 := by
  rw [hr.main]
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hr.ne

theorem lower_weight : (m-1)*a+s < m*(a-r.b)+w := by
  by_contra! hn
  have hh : layer (delta l h u v) (m*(a-r.b)+w) = 0 :=
    layers_agree (agree_sub.mpr q.interval) (by omega)
  have he := congrArg (pd (a-r.b) m) hh
  rw [pd_layer,ite_eq_left (by omega),Nat.add_sub_cancel_left,pd_zero_poly] at he
  exact hr.nonzero (by rw [geom_coeff,he,map_zero])

theorem mixed_before (hi : a-r.b ≤ i) (hi' : i ≤ a) :
    X^w ∣ geom (pderiv i (pd (a-r.b) m (delta l h u v))) := by
  have he := Earlier.pair hi hi'
  have hz := (hr.lift he).full_low
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [pd_mixed_extract he r.half r.b_pos (by simp),X_pow_dvd_iff.mp hz j hj,pd_zero_poly,
    map_zero,map_zero]

theorem mixed_low (hi : a-r.b < i) (hi' : i ≤ a) :
    (geom (pderiv i (pd (a-r.b) (m-1) (delta l h u v)))).coeff w = 0 := by
  have he := Earlier.pair hi.le hi'
  have hm := q.three
  have hp := he.above r.half r.b_pos _ he.mem
  rw [pd_mixed_extract he r.half r.b_pos (by simp),hr.form he,pd_comm,pderiv_mul,pderiv_pow,
    show pderiv i (p (a-r.b)) = 0 from pderiv_X_of_ne hi.ne,mul_zero,zero_mul,zero_add]
  rw [show p (a-r.b)^m = p (a-r.b)^(m-1+1) from congrArg _ (Nat.sub_add_cancel (by omega)).symm]
  exact clear_lower hp _ _

end Row

namespace Row
variable (hr : Row r x w f)
include hr

theorem forbidden (hi : a-r.b ≤ i) (hi' : i ≤ a)
    (he : m*a+s+1=m*(a-r.b)+i+w) : False := by
  have hb := r.half
  have hm := q.three
  have hv := mixed_completion (zero_delta q.toPair) (by omega : 0 < a-r.b)
    (by omega : 0 < i) he
  have hq := congrArg (fun F => (geom F).coeff w) hv
  rw [map_add,map_nsmul,map_add,early_complete (hr.mixed_before hi hi'),add_zero,
    geom_layer,geom_layer,coeff_add,nsmul_eq_mul,coeff_natCast_mul,← nsmul_eq_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    ite_eq_left rfl,ite_eq_left rfl,map_zero,coeff_zero] at hq
  rcases hi.eq_or_lt with rfl|hi
  · have he' : pderiv (a-r.b) (pd (a-r.b) (m-1) (delta l h u v)) =
        pd (a-r.b) m (delta l h u v) := by rw [← pd_succ,Nat.sub_add_cancel (by omega)]
    rw [he',← succ_nsmul,nsmul_eq_mul] at hq
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hr.nonzero hq
  rw [hr.mixed_low hi hi',smul_zero,zero_add] at hq
  exact hr.nonzero hq

theorem long : (m+1)*r.b+s+2 ≤ a+w := by
  have hb := r.half
  have hm := q.three
  have hn := hr.lower_weight
  have hg := hr.upper
  have h₁ : w ≤ m*r.b := hg.trans (Nat.mul_le_mul_left _ (by have := r.size; omega))
  have h₂ : m*(a-r.b)+m*r.b = m*a := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have h₃ : (m-1)*a+a = m*a := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  rw [Nat.succ_mul]
  by_contra! he
  exact hr.forbidden (i := m*r.b+s+1-w) (by omega) (by omega) (by omega)

end Row

/-- The earlier-completion interval, valid also at m = 3. -/
theorem alpharoom (tr : Trail q strong r) (hd : r.disjoint) :
    (m+1)*r.b+s+2 ≤ a+m*(r.d-2) := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨w,f,hw⟩ := Record.row tr hd hx
  exact hw.long.trans (Nat.add_le_add_left hw.upper a)



theorem budget (tr : Trail q strong r) (hd : r.disjoint) :
    m*(r.b-r.d+2)+r.b+s+2 ≤ a := by
  have hr := alpharoom tr hd
  have he : m*(r.b-r.d+2)+m*(r.d-2)=m*r.b := by
    rw [← Nat.mul_add]
    congr 1
    have := r.geo_le
    have := r.size
    omega
  rw [Nat.succ_mul] at hr
  omega

theorem spaced (tr : Trail q strong r) (hd : r.disjoint) : 2*r.b+k < a := by
  rcases tr.segment with he|⟨ht,hh⟩
  · have hv := (Nat.mul_le_mul_right k q.three).trans_lt q.narrow
    omega
  have hu := Nat.mul_le_mul_right (r.b-r.d+2) q.three
  have hb := budget tr hd
  omega

theorem room_four (tr : Trail q strong r) (hd : r.disjoint) (hm : 4 ≤ m) :
    2*(r.b+r.geo) < a := by
  have hg := r.geo_lt
  rcases tr.segment with he|⟨ht,hh⟩
  · have hv := (Nat.mul_le_mul_right k hm).trans_lt q.narrow
    have := tr.small
    omega
  have hu := Nat.mul_le_mul_right (r.b-r.d+2) hm
  have hb := budget tr hd
  omega

structure LocalBudget (a b e : ℕ) : Prop where
  outer : 2*b+e < a
  inner : 2*e < a-b
  third : a < 3*(a-(b+e))
  second : a-2*(a-(b+e)) < e

theorem local_budget (tr : Trail q strong r) (hd : r.disjoint) {e : ℕ}
    (hp : 0 < e) (he : e ≤ r.geo) : LocalBudget a r.b e := by
  have := spaced tr hd
  have := tr.geo_lt
  have := r.lower
  constructor <;> omega


end StanleyM3.Disjoint
