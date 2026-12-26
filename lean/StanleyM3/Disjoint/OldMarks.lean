module
public import StanleyM3.Disjoint.Lift

/-! At a disjoint record, freeing any earlier marks preserves every
leading cross factor. Its only mark is the current one. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open HighCol (At scaled cross)
open MvPolynomial (pderiv)
variable {a m n i j s c k w b : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}
variable {S : Finset ℕ} {F G : R}

def stamp (i : ℕ) (c : ℚ[X]) := decode c * p 1^i

theorem stamp_mul (i j : ℕ) (c d : ℚ[X]) :
    stamp (i+j) (c*d) = stamp i c * stamp j d := by
  rw [stamp,stamp,stamp,pow_add,map_mul]; ring

def indicator (n i : ℕ) := if i=n then 1 else 0

structure Earlier (a b : ℕ) (S : Finset ℕ) : Prop where
  mem : a-b ∈ S
  high : ∀ i ∈ S, a-b ≤ i ∧ i ≤ a

theorem Earlier.tall (he : Earlier a b S) (hb : 2*b < a) (hp : 0 < b) :
    Tall a S (indicator (a-b)) := by
  refine ⟨fun i hi => ⟨(he.high _ hi).2,by have := he.high _ hi; omega⟩,?_,?_,?_⟩
  · intro i _; unfold indicator; split <;> omega
  · exact ite_eq_right (by omega)
  exact ite_eq_right (by omega)

theorem earlier_mark_order (tr : Trail q strong r) (he : Earlier a r.b S)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ∈ S) (hne : i ≠ a-r.b) :
    X^r.d ∣ base encode (pderiv i (x.Q-y.Q)) := by
  have ht := he.high i hi
  have hh := Record.earlier_mark tr hx hy (j := a-i) (by omega)
  rw [markAt,markAt,E_eq (q.maximal x hx),E_eq (q.maximal y hy),
    Nat.sub_sub_self ht.2] at hh
  apply encode_order
  rw [map_sub,map_sub]
  exact hh

theorem old_cross (tr : Trail q strong r) (he : Earlier a r.b S)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.d (entries S y - entries S x)
      (C (p (a-r.b)) * base encode (pderiv (a-r.b) (y.Q-x.Q))) := by
  have hg : (wt (y.Q-x.Q)).natDegree ≤ a := by
    rw [map_sub]
    exact (natDegree_sub_le ..).trans (max_le ((bounds _).1.trans_eq (q.maximal _ hy))
      ((bounds _).1.trans_eq (q.maximal _ hx)))
  have ht : X^r.d ∣ base encode (y.Q-x.Q) := base_agree _
    ((q.failure.prefix.qagree q.toPair (by have := q.half; omega) hy hx).mono tr.small)
  rw [entries,scaled,scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,q.maximal _ hy,
    sub_sub_sub_cancel_right,free_linear (he.tall r.half r.b_pos).tall hg]
  rw [← add_sum_erase _ _ he.mem,Close,← add_assoc,add_sub_right_comm,add_sub_cancel_right]
  exact dvd_add ht (dvd_sum fun i hi => dvd_mul_of_dvd_right
    (earlier_mark_order tr he hy hx (mem_erase.mp hi).2 (mem_erase.mp hi).1) _)

theorem lead_of_close {P Q : R[X]} (he : Close n P Q) (hi : i < n) (hq : At Q i F) :
    At P i F := ⟨(he.mono hi.le).dvd hq.dvd,(he.coeff hi).trans hq.coeff⟩

theorem old_factor (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : r.seg y ≠ r.seg x) : ∃ i f, r.geo ≤ i ∧ i ≤ r.d-2 ∧ f ≠ 0 ∧
    ∀ S, Earlier a r.b S →
      At (entries S y - entries S x) i (p (a-r.b) * stamp i f) := by
  have hh := r.slope_contact tr hy hx hn
  unfold Close at hh
  rw [X_pow_dvd_iff] at hh
  push Not at hh
  let i := Nat.find hh
  obtain ⟨hi,hn⟩ := Nat.find_spec hh
  change i < r.d-1 at hi
  let G := pderiv (a-r.b) (y.Q-x.Q)
  have he : geom G = r.slope y - r.slope x := by
    simp only [G,map_sub,Record.slope,markAt,E_eq (q.maximal x hx),E_eq (q.maximal y hy)]
  have hz : X^i ∣ geom G := by
    rw [he]
    exact X_pow_dvd_iff.mpr fun j hj => not_not.mp (fun hn => Nat.find_min hh hj ⟨by omega,hn⟩)
  have hf : (geom G).coeff i ≠ 0 := he.symm ▸ hn
  have hmin := r.slope_agree tr hy hx
  have hg : r.geo ≤ i := le_of_not_gt fun h => hn (X_pow_dvd_iff.mp hmin _ h)
  refine ⟨i,_,hg,by omega,hf,fun S hS => ?_⟩
  apply lead_of_close (old_cross tr hS hx hy) (by omega)
  refine ⟨dvd_mul_of_dvd_right (encode_order hz) _,?_⟩
  rw [coeff_C_mul,encoded_layer]; rfl


theorem old_product (tr : Trail q strong r) (hx : x ∈ l+h)
    {t : Multiset RTree} (ht : ∀ y ∈ t, y ∈ l+h ∧ r.seg y ≠ r.seg x) :
    ∃ i f, t.card*r.geo ≤ i ∧ i ≤ t.card*(r.d-2) ∧ f ≠ 0 ∧
    ∀ S, Earlier a r.b S →
      At (array S t x) i (p (a-r.b)^t.card * stamp i f) := by
  induction t using Multiset.induction_on with
  | empty =>
    refine ⟨0,1,by simp,by simp,one_ne_zero,fun S _ => ?_⟩
    simp only [array,cross,Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,stamp,
      pow_zero,map_one,mul_one]
    exact ⟨by simp,by simp⟩
  | @cons y t ih =>
    obtain ⟨hy,hn⟩ := ht y (Multiset.mem_cons_self ..)
    obtain ⟨j,c,hj,hj',hc,h₁⟩ := old_factor tr hx hy hn
    obtain ⟨i,d,hi,hi',hd,h₂⟩ := ih (fun z hz => ht _ (Multiset.mem_cons_of_mem hz))
    rw [Multiset.card_cons,Nat.succ_mul,Nat.succ_mul]
    refine ⟨j+i,c*d,by omega,by omega,mul_ne_zero hc hd,fun S hS => ?_⟩
    rw [array,HighCol.cross_cons,pow_succ',stamp_mul,mul_mul_mul_comm]
    exact (h₁ S hS).mul (h₂ S hS)

structure Row (r : Record q) (x : RTree) (w : ℕ) (f : ℚ[X]) : Prop where
  left : x ∈ l
  lower : m*r.geo ≤ w
  upper : w ≤ m*(r.d-2)
  ne : f ≠ 0
  cross : ∀ S, Earlier a r.b S → At (array S h x) w (p (a-r.b)^m * stamp w f)

theorem Record.row (tr : Trail q strong r) (hd : r.disjoint) (hx : x ∈ l) :
    ∃ w f, Row r x w f := by
  obtain ⟨i,f,h₁,h₂,h₃,h₄⟩ := old_product tr (show x ∈ l+h by simp [hx]) (t := h)
    (fun y hy => ⟨by simp [hy],(hd x hx y hy).symm⟩)
  rw [q.lenR] at h₁ h₂ h₄
  exact ⟨i,f,hx,h₁,h₂,h₃,h₄⟩

variable {f : ℚ[X]}
namespace Row
variable (row : Row r x w f)
include row

theorem lift (he : Earlier a r.b S) : Leading a l h u v S w := by
  have hr := row.cross _ he
  apply root_lift q row.left (he.tall r.half r.b_pos) hr.dvd
  rw [hr.coeff,High,map_mul,map_pow,cost_p,indicator,ite_eq_left rfl,pow_one,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem value (he : Earlier a r.b S) :
    (free S (delta l h u v)).coeff w =
      -(p (a-r.b)^m * stamp w f) * (free S (forest v)).coeff 0 := by
  rw [(row.lift he).full_value q.toPair row.left (row.cross S he).dvd,(row.cross S he).coeff]

end Row


end StanleyM3.Disjoint
