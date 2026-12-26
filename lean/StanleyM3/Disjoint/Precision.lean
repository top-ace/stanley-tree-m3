module
public import StanleyM3.Disjoint.Records
public import StanleyM3.HighCol.GraphRows
public import StanleyM3.Pairing.Labels

/-! Cost precision for a graded deformation and its monic part.
The comparison includes both smaller products, even when they differ. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)
open HighCol (scaled factors cross)
open Moments (rootsPoly)
variable {a m s n k j : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {φ : R →ₐ[ℚ] R[X]} {f : RTree → R[X]}

def Precision (f : RTree → R[X]) (l h : Multiset RTree) (n : ℕ) : Prop :=
  ∀ i, X^n ∣ (factors f l - factors f h).coeff i

theorem graded_product {t : Multiset RTree} {g : RTree → R}
    (he : ∀ y ∈ t, X^k ∣ φ (g y)) : X^(t.card*k) ∣ φ (t.map g).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons y t ih =>
    rw [Multiset.card_cons,Nat.succ_mul,add_comm,pow_add,Multiset.map_cons,
      Multiset.prod_cons,map_mul]
    exact mul_dvd_mul (he y (by simp)) (ih fun z hz => he z (by simp [hz]))

theorem graded_dvd (p : Pair a m s l h u v) (hφ : Graded φ)
    (hx : x ∈ l) (hc : ∀ y ∈ h, X^k ∣ φ (tailQ y-tailQ x)) :
    ∀ i, X^(m*k) ∣ (transformed a l h u v φ).coeff i := by
  have hz : layer ((φ (-tailQ x)).coeff 0) 0 ≠ 0 := by
    rw [hφ.comm,show layer (-tailQ x) 0 = -layer (tailQ x) 0 by simp [layer],
      tail_prefix (x:=x) rfl _ x.order_pos,P_zero,map_neg,map_one,coeff_neg,coeff_one,
      ite_eq_left rfl,neg_ne_zero]; exact one_ne_zero
  apply p.eval_dvd hφ hz
  rw [transformed,cost_at_mark,delta,map_sub,map_mul,true_root hx (p.left x hx),
    zero_mul,zero_sub,map_mul,other_product p.right,map_neg φ,map_mul φ,← p.lenR]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (graded_product (g := fun y => tailQ y-tailQ x) hc) _)

theorem remove_minor (p : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ i, X^n ∣ (transformed a l h u v φ).coeff i) : Precision (scaled φ) l h n := by
  have hh := hd m
  rw [transformed_coeff,p.col_top,map_sub] at hh
  intro i
  apply cancel_cost (HighCol.small_unit hφ u)
  have he := hd i
  rw [HighCol.transformed_difference p,HighCol.difference,coeff_sub,coeff_mul_C,coeff_mul_C] at he
  rw [coeff_sub,sub_mul,show ∀ A B D E : R[X], A*D-B*D = (A*D-B*E) - B*(D-E)
    from fun _ _ _ _ => by ring]
  exact dvd_sub he (dvd_mul_of_dvd_right hh _)

theorem graded_precision (p : Pair a m s l h u v) (hφ : Graded φ)
    (hx : x ∈ l) (hc : ∀ y ∈ h, X^k ∣ φ (tailQ y-tailQ x)) :
    Precision (scaled φ) l h (m*k) := remove_minor p hφ (graded_dvd p hφ hx hc)

theorem translated_roots {S : Type} [CommRing S] (π : R[X] →+* S)
    (f : RTree → R[X]) (B : R[X]) {x : Fin m → RTree} (hx : univ.val.map x = l) :
    ((factors f l).map π).comp (X-C (π B)) =
    rootsPoly (fun i => π (B-f (x i))) := by
  rw [HighCol.factors,list_prod hx,Polynomial.map_prod,Polynomial.prod_comp]
  change _ = ∏ i, (X-C (π (B-f (x i))))
  refine prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comp,X_comp,C_comp,map_sub,map_sub]
  ring

theorem translated_power {S : Type} [CommRing S] (π : R[X] →+* S)
    (hl : l.card = m) (hh : h.card = m)
    (hd : ∀ i, π ((factors f l - factors f h).coeff i) = 0)
    (B : R[X]) (hj : j < m) : π (bracket l h (fun x => (f x-B)^j)) = 0 := by
  have hp : (factors f l).map π = (factors f h).map π := by
    ext i
    rw [coeff_map,coeff_map,← sub_eq_zero,← map_sub,← coeff_sub,hd]
  obtain ⟨xs,hx⟩ := listing l hl
  obtain ⟨ys,hy⟩ := listing h hh
  have he := congrArg (fun F => Polynomial.comp F (X-C (π B))) hp
  change ((_ : R[X][X]).map π).comp _ = _ at he
  have he' := (translated_roots π f B hx).symm.trans (he.trans (translated_roots π f B hy))
  have hq := Moments.powers_of_constant (a := 0) (by rw [he',sub_self,map_zero] :
    rootsPoly (fun i => π (B-f (xs i))) - rootsPoly (fun i => π (B-f (ys i))) = C 0) hj
  have ht : π (bracket l h (fun x => (f x-B)^j)) = 0 := by
    have hc (x : RTree) : π ((f x-B)^j) = (-1)^j * π (B-f x)^j := by
      rw [map_pow,← mul_pow]
      congr 1
      rw [map_sub,map_sub]
      ring
    rw [bracket,list_sum hx,list_sum hy,map_sub,map_sum,map_sum]
    simp only [hc,← mul_sum]
    unfold Moments.power at hq
    rw [hq,sub_self]
  exact ht

theorem Precision.power (hd : Precision f l h n) (hl : l.card = m) (hh : h.card = m)
    (B : R[X]) (hj : j < m) : X^n ∣ bracket l h (fun x => (f x-B)^j) := by
  let π := Ideal.Quotient.mk (truncation n)
  have hp (i) : π ((factors f l - factors f h).coeff i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hd i))
  have ht := translated_power (f := f) (S := Jet n) π hl hh hp B hj
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht)


section Bracket
variable {K S : Type} [CommRing K] [CommRing S] {f g : RTree → K}

theorem bracket_eq (he : ∀ x ∈ l+h, f x = g x) : bracket l h f = bracket l h g := by
  have hh (t : Multiset RTree) (ht : ∀ x ∈ t, x ∈ l+h) : t.map f = t.map g :=
    Multiset.map_congr rfl fun x hx => he _ (ht x hx)
  rw [Pairing.bracket,Pairing.bracket,hh l (by intro x hx; simp [hx]),hh h (by intro x hx; simp [hx])]

theorem bracket_mul (l h : Multiset RTree) (c : K) (f : RTree → K) :
    bracket l h (fun x => c * f x) = c * bracket l h f := by
  have hh (t : Multiset RTree) : (t.map (fun x => c * f x)).sum = c * (t.map f).sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x t ih => simp [ih,mul_add]
  rw [bracket,bracket,hh,hh,mul_sub]

theorem bracket_map (l h : Multiset RTree) (π : K →+* S) (f : RTree → K) :
    π (bracket l h f) = bracket l h (fun x => π (f x)) := by
  simp only [bracket,map_sub,map_multiset_sum,Multiset.map_map,Function.comp_def]

end Bracket

theorem Precision.normalized (hd : Precision f l h (m*k)) (hl : l.card = m) (hh : h.card = m)
    {B : R[X]} {G : RTree → R[X]} (he : ∀ x ∈ l+h, f x = B + X^k * G x)
    (hj : j < m) : X^k ∣ bracket l h (fun x => (G x)^j) := by
  have hq := hd.power hl hh B hj
  have he' (x) (hx : x ∈ l+h) : (f x-B)^j = X^(j*k)*(G x)^j := by
    rw [he _ hx,add_sub_cancel_left,mul_pow,← pow_mul,mul_comm k]
  rw [bracket_eq he',bracket_mul] at hq
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [← coeff_X_pow_mul _ (j*k)]
  exact X_pow_dvd_iff.mp hq _ (lt_of_lt_of_le (by omega : i+j*k < j*k+k)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hj))

theorem normalized_power (p : Pair a m s l h u v) (hφ : Graded φ)
    {B : R[X]} {G : RTree → R[X]} (he : ∀ x ∈ l+h, φ (tailQ x) = B + X^k * G x)
    (hj : j < m) : X^k ∣ bracket l h (fun x => (G x)^j) := by
  obtain ⟨x,hx⟩ := p.exists_left
  have hh (y) (hy : y ∈ h) : X^k ∣ φ (tailQ y-tailQ x) := by
    rw [map_sub,he y (by simp [hy]),he x (by simp [hx]),add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_right _ _
  exact (graded_precision p hφ hx hh).normalized p.lenL p.lenR he hj


end StanleyM3.Disjoint
