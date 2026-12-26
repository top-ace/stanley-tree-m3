module
public import StanleyM3.Disjoint.GeoNext

/-! Isolation of a single pair by a product of all the other slopes.
In an off-target row the error in the vanishing self-factor pays the
contact omitted at the target. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)
variable {a m s c k d e w p n : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {α : Type} {g : RTree → α}
variable {A B : Fin m → Series} {L U : RTree → Series} {τ : Fin m → ℕ}

theorem product_order {t : Finset (Fin m)} (hne : ∀ j ∈ t, A j ≠ 0)
    (hτ : ∀ j ∈ t, (A j).natTrailingDegree = τ j) :
    (∏ j ∈ t, A j).natTrailingDegree = ∑ j ∈ t, τ j := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hx j (hj : j ∈ t) := hne j (mem_insert_of_mem hj)
    rw [prod_insert hi,natTrailingDegree_mul (hne i (by simp)) (prod_ne_zero_iff.mpr hx),
      hτ i (by simp),ih hx (fun j hj => hτ _ (mem_insert_of_mem hj)),sum_insert hi]

theorem product_change (t : Finset (Fin m))
    (he : ∀ j ∈ t, Close (τ j+n) (A j) (B j))
    (hb : ∀ j ∈ t, X^(τ j) ∣ B j) :
    (X^(∑ j ∈ t, τ j) ∣ ∏ j ∈ t, B j) ∧
    Close ((∑ j ∈ t, τ j)+n) (∏ j ∈ t, A j) (∏ j ∈ t, B j) := by
  induction t using Finset.induction_on with
  | empty => simp [Close]
  | @insert i t hi ih =>
    obtain ⟨ht,hc⟩ := ih (fun j hj => he _ (mem_insert_of_mem hj))
      (fun j hj => hb _ (mem_insert_of_mem hj))
    have hh := hb i (mem_insert_self ..)
    have ha := he i (mem_insert_self ..)
    have hd := (ha.mono (Nat.le_add_right _ _)).dvd hh
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    refine ⟨by rw [pow_add]; exact mul_dvd_mul hh ht,?_⟩
    rw [Close,show A i * _ - B i * _ =
      ((∏ j ∈ t, A j) - ∏ j ∈ t, B j) * A i +
        (A i-B i) * ∏ j ∈ t, B j by ring]
    apply dvd_add
    · rw [Nat.add_assoc,Nat.add_comm (τ i),pow_add]
      exact mul_dvd_mul hc hd
    rw [Nat.add_right_comm,pow_add]
    exact mul_dvd_mul ha ht

def isolateAt (T : Fin m → Series) (L U : RTree → Series) (j : Fin m) (x : RTree) :=
  ∏ k ∈ univ.erase j, (U x-T k*L x)

def isolateLead (T : Fin m → Series) (i j : Fin m) := ∏ k ∈ univ.erase j, (T i-T k)

theorem isolate_row {T : Fin m → Series} {x : RTree} {i j : Fin m}
    (he : Close (d+e) (U x) (T i*L x)) (hτ : ∀ k ∈ univ.erase j, τ k ≤ e)
    (hd : ∀ k ∈ univ.erase j, X^(τ k) ∣ T i-T k) :
    Close ((∑ k ∈ univ.erase j, τ k)+d) (isolateAt T L U j x)
      (isolateLead T i j * L x^(m-1)) := by
  have hh := product_change (τ := τ) (A := fun k => U x - T k*L x)
    (B := fun k => (T i - T k)*L x) (n := d) (univ.erase j)
    (fun k hk => by
      rw [sub_mul]
      exact (he.mono (by have := hτ k hk; omega)).sub (Close.refl ..))
    (fun k hk => dvd_mul_of_dvd_left (hd _ hk) _)
  have hv := hh.2
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ j),
    card_univ,Fintype.card_fin] at hv
  exact hv

def reach (T : Fin m → Series) (i j : Fin m) := (T i-T j).natTrailingDegree

def fill (T : Fin m → Series) (i j k : Fin m) :=
  if k=i then reach T i j else reach T i k

theorem sum_fill (T : Fin m → Series) (i j : Fin m) :
    (∑ k ∈ univ.erase j, fill T i j k) = ∑ k, reach T i k := by
  have he : (∑ k, fill T i j k) = reach T i j + ∑ k, reach T i k := by
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (reach T i) (mem_univ i)]
    have ht : reach T i i = 0 := by simp [reach]
    rw [ht,zero_add,show fill T i j i = _ from ite_eq_left rfl]
    exact congrArg (_ + ·) (sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1)
  rw [← add_sum_erase _ _ (mem_univ j),show fill T i j j = reach T i j by simp [fill]] at he
  exact add_left_cancel he


variable {T : Fin m → Series}

structure Criterion (d e w : ℕ) (x y : Fin m → RTree) (T : Fin m → Series)
    (L U : RTree → Series) : Prop where
  size : 2 ≤ m
  separate : Function.Injective T
  short : ∀ i j, reach T i j ≤ e
  unit : ∀ i, (L (x i)).coeff 0 = 1 ∧ (L (y i)).coeff 0 = 1
  product : ∀ i, Close (d+e) (U (x i)) (T i*L (x i)) ∧ Close (d+e) (U (y i)) (T i*L (y i))
  contact : ∀ i, ∃ p < d, w = p + ∑ j, reach T i j ∧
    Close p (L (x i)) (L (y i)) ∧ (L (x i)-L (y i)).coeff p ≠ 0

namespace Criterion
variable (h₀ : Criterion d e w x y T L U)
include h₀

theorem expansion (i j : Fin m) :
    Close (w+1) (isolateAt T L U j (x i) - isolateAt T L U j (y i))
      (isolateLead T i j * (L (x i)^(m-1)-L (y i)^(m-1))) := by
  obtain ⟨p,hp,hw,_⟩ := h₀.contact i
  have hτ (k : Fin m) (_ : k ∈ univ.erase j) : fill T i j k ≤ e := by
    unfold fill; split <;> apply h₀.short
  have hd (k : Fin m) (_ : k ∈ univ.erase j) : X^(fill T i j k) ∣ T i-T k := by
    unfold fill
    split
    · subst k; rw [sub_self]; exact dvd_zero _
    exact X_pow_dvd_iff.mpr fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have he := (isolate_row (h₀.product i).1 hτ hd).sub (isolate_row (h₀.product i).2 hτ hd)
  rw [sum_fill,← mul_sub] at he
  exact he.mono (by omega)

theorem away (i j : Fin m) (hne : i ≠ j) :
    (isolateAt T L U j (x i) - isolateAt T L U j (y i)).coeff w = 0 := by
  have he : isolateLead T i j = 0 := prod_eq_zero (mem_erase.mpr ⟨hne,mem_univ i⟩) (sub_self _)
  rw [(h₀.expansion i j).coeff (Nat.lt_succ_self _),he,zero_mul,coeff_zero]

theorem here (j : Fin m) :
    (isolateAt T L U j (x j) - isolateAt T L U j (y j)).coeff w ≠ 0 := by
  obtain ⟨p,hp,hw,he,hn⟩ := h₀.contact j
  have hne (i) (hi : i ∈ univ.erase j) : T j - T i ≠ 0 :=
    sub_ne_zero.mpr (h₀.separate.ne (mem_erase.mp hi).1.symm)
  have hh : (isolateLead T j j).natTrailingDegree = ∑ i, reach T j i := by
    rw [isolateLead,product_order (τ := reach T j) hne (fun _ _ => rfl),
      Finset.sum_erase _ (by simp [reach])]
  have ht : isolateLead T j j ≠ 0 := prod_ne_zero_iff.mpr hne
  have hv : (L (x j)^(m-1)-L (y j)^(m-1)).natTrailingDegree = p := by
    apply order_at (he.pow _)
    rw [coeff_sub,pow_edge he (h₀.unit j).1 (h₀.unit j).2,← coeff_sub]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by have := h₀.size; omega)) hn
  have hz : L (x j)^(m-1)-L (y j)^(m-1) ≠ 0 := by
    have hh' : 0 < p := by
      by_contra! hv'
      have hh := Nat.eq_zero_of_le_zero hv'
      rw [hh,coeff_sub,(h₀.unit j).1,(h₀.unit j).2,sub_self] at hn
      exact hn rfl
    intro hz
    rw [hz,natTrailingDegree_zero] at hv
    omega
  rw [(h₀.expansion j j).coeff (Nat.lt_succ_self _),hw,Nat.add_comm,
    ← hh,← hv,← natTrailingDegree_mul ht hz]
  exact trailingCoeff_ne_zero.mpr (mul_ne_zero ht hz)

/-- Lemma isolate. Each of the m possible targets supplies a separating
polynomial moment of degree m−1. -/
theorem isolate (ix : Index g l h x y) (j : Fin m) :
    ¬ X^(w+1) ∣ bracket l h (isolateAt T L U j) := by
  intro hd
  have hh := X_pow_dvd_iff.mp hd w (Nat.lt_succ_self _)
  rw [ix.sum,finsetSum_coeff,sum_eq_single_of_mem j (mem_univ j)
    (fun i _ hi => h₀.away i j hi)] at hh
  exact h₀.here j hh

end Criterion



theorem Criterion.impossible {ι : Type} {A : RTree → Series} {S : Finset ι}
    {B : ι → RTree → Series} (h₀ : Criterion d e w x y T L U)
    (ix : Index g l h x y) (hm : Joint l h (w+1) m A S B)
    (hL : Generated (l+h) A S B L) (hU : Generated (l+h) A S B U) : False := by
  let j : Fin m := ⟨0,by have := h₀.size; omega⟩
  let φ (i : Fin m) (z : RTree) := U z-T i*L z
  let t := univ.erase j
  let fs := t.toList.map φ
  have he (F) (hF : F ∈ fs) : Generated (l+h) A S B F := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hF
    exact hU.sub (Generated.scale _ hL)
  have hd : fs.length < m := by
    rw [show fs = t.toList.map φ from rfl,List.length_map,Finset.length_toList,
      card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
    have := h₀.size
    omega
  have hu := Ideal.mem_span_singleton.mp (hm.moment.list fs he hd)
  apply h₀.isolate ix j
  have hh (z : RTree) :
      (fs.map fun f => f z).prod = isolateAt T L U j z := by
    rw [show fs = t.toList.map φ from rfl,List.map_map,Finset.prod_map_toList]
    rfl
  simp_rw [hh] at hu
  exact hu


end StanleyM3.Disjoint
