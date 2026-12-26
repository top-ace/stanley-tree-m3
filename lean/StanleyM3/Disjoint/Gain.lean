module
public import StanleyM3.Disjoint.AffPath

/-! Extra precision from known cross contacts. Scaling every free
increment by one more power yields the entire first layer, including
its last coefficient, for all moments of degree less than m. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
open HighCol (scaled cross)
open Pairing (bracket)
open Obstruction (skipCost skipCost_coeff)
variable {t₀ : Multiset RTree} {f : RTree → R[X]} {φ : R →ₐ[ℚ] R[X]}
variable {D : ℕ → ℕ} {S : Finset ℕ} {η : RTree → ℕ} {χ : R →ₐ[ℚ] R}

theorem scaled_gain (hc : ∀ y ∈ t₀, X^(b+η y) ∣ f y - f x) :
    X^(t₀.card*b+(t₀.map η).sum) ∣ cross f t₀ x := by
  induction t₀ using Multiset.induction_on with
  | empty => simp
  | cons y t ih =>
    rw [HighCol.cross_cons,Multiset.card_cons,Nat.succ_mul,Multiset.map_cons,Multiset.sum_cons,
      show t.card*b+b+(η y + (t.map η).sum) = b + η y + (t.card*b+(t.map η).sum) by omega,
      pow_add]
    exact mul_dvd_mul (hc _ (by simp)) (ih fun z hz => hc _ (Multiset.mem_cons_of_mem hz))

theorem graded_gain (q : Pair a m s l h u v) (hφ : Graded φ) (hx : x ∈ l)
    (hc : ∀ y ∈ h, X^(b+η y) ∣ scaled φ y - scaled φ x) :
    Precision (scaled φ) l h (m*b+(h.map η).sum) := by
  have hz : layer ((φ (-tailQ x)).coeff 0) 0 ≠ 0 := by
    rw [hφ.comm,show layer (-tailQ x) 0 = -layer (tailQ x) 0 by simp [layer],
      tail_prefix (x:=x) rfl _ x.order_pos,P_zero,map_neg,map_one,coeff_neg,coeff_one,
      ite_eq_left rfl,neg_ne_zero]; exact one_ne_zero
  apply remove_minor q hφ
  apply q.eval_dvd hφ hz
  rw [map_neg,HighCol.transformed_difference q,show φ (tailQ x) = scaled φ x from rfl,HighCol.difference_eval hx]
  rw [← q.lenR]
  exact dvd_mul_of_dvd_left (scaled_gain hc) _

theorem Precision.gain (hd : Precision f l h (m*b+w)) (hl : l.card = m) (hh : h.card = m)
    {B : R[X]} {G : RTree → R[X]} (he : ∀ x ∈ l+h, f x = B + X^b * G x)
    (hj : j < m) : X^(w+b) ∣ bracket l h (fun x => (G x)^j) := by
  have hq := hd.power hl hh B hj
  have he' (x) (hx : x ∈ l+h) : (f x-B)^j = X^(j*b)*(G x)^j := by
    rw [he _ hx,add_sub_cancel_left,mul_pow,← pow_mul,mul_comm b]
  rw [bracket_eq he',bracket_mul] at hq
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [← coeff_X_pow_mul _ (j*b)]
  have := Nat.mul_le_mul_right b hj
  rw [Nat.succ_mul] at this
  exact X_pow_dvd_iff.mp hq _ (by omega)

theorem Marks.translate (q : Alpha a m s c k l h u v) (hb : b ≤ k)
    (hw : Marks χ b (l+h) S D) (Z : ℕ → ℕ) :
    ∃ B, ∀ x ∈ l+h, scaled (charge χ b S D Z) x =
      B + X^b * pencil (bare χ b) S p (slope χ D) Z x := by
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  refine ⟨charge χ b S D Z (tailQ y) - X^b*pencil (bare χ b) S p (slope χ D) Z y,?_⟩
  intro x hx
  have hh := mono_dvd (base_agree χ (q.failure.prefix.qagree q.toPair
    (by have := q.half; omega) hx hy')) hb
  rw [map_sub] at hh
  have he : scaled (charge χ b S D Z) x - charge χ b S D Z (tailQ y) =
      charge χ b S D Z (x.Q-y.Q) := by
    rw [scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,q.maximal _ hy',sub_sub_sub_cancel_right]
  rw [hw.difference Z hx hy',map_sub (base χ),skip_sub hh] at he
  simp only [mul_sub,sum_sub_distrib] at he
  unfold pencil bare
  linear_combination he

theorem close_skip {K : Type} [CommRing K] {F G : K[X]} (hc : Close (d+n) F G) :
    Close n (skipCost d F) (skipCost d G) := by
  apply Close.of_coeff
  intro i hi
  rw [skipCost_coeff,skipCost_coeff,hc.coeff (by omega)]

theorem Marks.gain (q : Alpha a m s c k l h u v) (hb : b ≤ k)
    (hw : Marks χ b (l+h) S D) (hx : x ∈ l)
    (hc : ∀ y ∈ h, b+η y ≤ k ∧
      ∀ i ∈ S, X^(D i+η y) ∣ base χ (pderiv i (y.Q-x.Q))) :
    Joint l h ((h.map η).sum+b) m (bare χ b) S (slope χ D) := by
  apply polarize (b := p) (fun i _ => MvPolynomial.X_ne_zero i)
  intro Z j hj
  obtain ⟨B,he⟩ := hw.translate q hb Z
  apply Precision.gain _ q.lenL q.lenR he hj
  apply graded_gain q.toPair (moved_graded hw.pure S _ Z) hx
  intro y hy
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  obtain ⟨hn,hc'⟩ := hc _ hy
  change X^(b+η y) ∣ scaled (charge χ b S D Z) y - scaled (charge χ b S D Z) x
  rw [he _ hy',he _ hx',add_sub_add_left_eq_sub,← mul_sub,pow_add]
  refine mul_dvd_mul (dvd_refl _) ?_
  rw [pencil,pencil,add_sub_add_comm,← sum_sub_distrib]
  apply dvd_add
  · have ha := mono_dvd (base_agree χ (q.failure.prefix.qagree q.toPair
      (by have := q.half; omega) hy' hx')) hn
    rw [map_sub] at ha
    exact close_skip (show Close _ _ _ from ha)
  apply dvd_sum
  intro i hi
  have ht := hc' _ hi
  rw [map_sub,map_sub] at ht
  rw [← mul_sub,← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (close_skip (show Close _ _ _ from ht)) _) _


def Exclusive (a : ℕ) (S : Finset ℕ) := ∀ i ∈ S, i ≤ a ∧ a < 2*i

theorem geo_gain (q : Alpha a m s c k l h u v) (hb : b ≤ k)
    (hh : Exclusive a S) (hd : ∀ i ∈ S, D i ≤ b)
    (hs : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, Close (D i) (deriv i x) (deriv i y))
    (hx : x ∈ l) (hc : ∀ y ∈ h, b+η y ≤ k ∧
      ∀ i ∈ S, Close (D i+η y) (deriv i y) (deriv i x)) :
    Joint l h ((h.map η).sum+b) m (geoA b) S (geoB D) := by
  have he (x) (hx : x ∈ l+h) (y) (hy : y ∈ l+h) (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      pderiv j (pderiv i (x.Q-y.Q)) = 0 := by
    have hg : a < i+j := by have := hh i hi; have := hh j hj; omega
    rw [map_sub,map_sub,quadratic_zero (q.maximal _ hx) hg (hh i hi).1,
      quadratic_zero (q.maximal _ hy) hg (hh i hi).1,sub_zero]
  have hw : Marks encode b (l+h) S D := by
    refine ⟨encode_pure,hd,?_,?_,?_⟩
    · intro x hx y hy i hi
      apply encode_order
      rw [map_sub,map_sub]; exact hs _ hx _ hy _ hi
    · intro x hx y hy i hi j hj
      rw [he x hx y hy i hi j hj,map_zero]
    intro x hx y hy i hi j hj z _
    rw [he x hx y hy i hi j hj,map_zero]
  have ht := (hw.gain (η := η) q hb hx (fun y hy =>
    ⟨(hc y hy).1,fun i hi => encode_order (by rw [map_sub,map_sub]; exact (hc y hy).2 _ hi)⟩)).map reset
  simp only [bare,slope,skip_map,reset_base] at ht
  exact ht

theorem geo_margin (q : Alpha a m s c k l h u v)
    (hh : Exclusive a S) (hx : x ∈ l)
    (hc : ∀ y ∈ h, η y < k ∧ ∀ i ∈ S, Close (η y) (deriv i y) (deriv i x)) :
    Joint l h ((h.map η).sum+1) m (geoA 1) S deriv := by
  have ht := geo_gain (b := 1) (η := η) (D := fun _ => 0) q q.positive hh
    (fun _ _ => by decide) (fun _ _ _ _ _ _ => by simp [Close]) hx
    (fun y hy => ⟨by have := (hc y hy).1; omega,fun i hi => by
      rw [zero_add]; exact (hc y hy).2 i hi⟩)
  have he : geoB (fun _ => 0) = deriv := by
    funext i x
    ext j
    rw [geoB,skipCost_coeff,deriv,Nat.zero_add]
  rwa [he] at ht

theorem generated_Q (q : Alpha a m s c k l h u v) (S : Finset ℕ) :
    Generated (l+h) (geoA 1) S deriv (fun x => geom x.Q) := by
  refine (Generated.scale X Generated.base).difference ?_ ?_
  · intro x hx y hy
    have he := skip_sub ((q.close_Q hx hy).mono q.positive)
    rw [pow_one,mul_sub] at he
    exact he
  obtain ⟨x,hx⟩ := q.exists_left
  exact ⟨x,by simp [hx]⟩

end StanleyM3.Disjoint
