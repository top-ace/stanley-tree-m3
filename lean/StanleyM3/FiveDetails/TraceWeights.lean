module
public import StanleyM3.FiveDetails.Reading

/-! A recursion on the omitted-factor polynomial for directional elementary differences. -/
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


def whole (U : Fin m → R) := ∏ i,(C (U i)+X)
def twisted (U V : Fin m → R) (d : ℕ) := pencil U (fun i => V i*U i^d)
def traceWeight (U V : Fin m → R) (d : ℕ) := ∑ i,V i*U i^d

theorem twisted_step (U V : Fin m → R) (d : ℕ) :
    (twisted U V d).coeff (d+1)=traceWeight U V d*(whole U).coeff (d+2)-
      (twisted U V (d+1)).coeff (d+2) := by
  rw [eq_sub_iff_add_eq,twisted,twisted,pencil_coeff,pencil_coeff,traceWeight,sum_mul,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [whole,← mul_prod_erase _ _ (mem_univ i),add_mul,coeff_add,coeff_C_mul,coeff_X_mul,pow_succ]
  ring

theorem twisted_match {U' V' : Fin m → R}
    (ha : ∀ d,d+2≤m → Agree ((m-2-d)*(k+1)) ((whole U).coeff (d+2)) 0)
    (hb : ∀ i,Agree w ((whole U).coeff i) ((whole U').coeff i))
    (hc : ∀ d,Agree (k+1) (traceWeight U' V' d) 0)
    (hd : ∀ d,d+2≤m → Agree (w+k+1-(m-2-d)*(k+1)) (traceWeight U V d) (traceWeight U' V' d))
    (hm : 1≤m) :
    Agree (w+k+1) ((pencil U V).coeff 1) ((pencil U' V').coeff 1) := by
  have he (r d : ℕ) (hr : d+r=m-1) :
      Agree (w+k+1) ((twisted U V d).coeff (d+1)) ((twisted U' V' d).coeff (d+1)) := by
    induction r generalizing d with
    | zero =>
      rw [twisted,twisted,coeff_eq_zero_of_natDegree_lt ((pencil_limit ..).trans_lt
        (by omega : m-1<d+1)),coeff_eq_zero_of_natDegree_lt
        ((pencil_limit ..).trans_lt (by omega : m-1<d+1))]
      exact Agree.refl _ _
    | succ r ih =>
      rw [twisted_step U V d,twisted_step U' V' d]
      refine Agree.sub ?_ (ih (d+1) (by omega))
      refine Agree.trans (G:=traceWeight U' V' d * (whole U).coeff (d+2)) ?_ ?_
      · rw [← agree_sub,← sub_mul]
        exact ((agree_sub.mpr (hd d (by omega))).vanish_mul (ha d (by omega))).mono (by omega)
      rw [← agree_sub,← mul_sub]
      exact ((hc d).vanish_mul (agree_sub.mpr (hb _))).mono (by omega)
  simpa only [twisted,pow_zero,mul_one] using he (m-1) 0 (by omega)

theorem weight_sel {f : RTree → R} (hh : ∀ t ∈ l,Agree r (f t) 0) (d : ℕ) :
    Agree (d*r) (sel f l d) 0 := by
  induction l using Multiset.induction_on generalizing d with
  | empty =>
    cases d with
    | zero => exact fun i hi => by omega
    | succ d => rw [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one,ite_eq_right (by omega)]
                exact Agree.refl _ _
  | cons t l ih =>
    cases d with
    | zero => exact fun i hi => by omega
    | succ d =>
      have ht := hh t (Multiset.mem_cons_self ..)
      have hv := ih (fun z hz => hh z (Multiset.mem_cons_of_mem hz))
      rw [sel_cons]
      exact (hv _).vanish_add ((ht.vanish_mul (hv d)).mono (by rw [Nat.succ_mul];omega))

theorem whole_eq (f : RTree → R) (hx : univ.val.map x=l) :
    whole (f ∘ x) = Pairing.linProd f (fun _ => 1) l := by
  simp only [whole,← hx,Pairing.linProd,Multiset.map_map,Function.comp_def,map_one,mul_one]
  rfl

end StanleyM3.FiveDetails
