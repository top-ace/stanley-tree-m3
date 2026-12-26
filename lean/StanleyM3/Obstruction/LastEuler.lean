module
public import StanleyM3.Obstruction.UnusedMark

/-! Weight one in (1+z,U) for each linear form gives weight m−2 for
the omitted elementary function. This separates P and U without division
of formal series. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv pderiv_mul)
variable {g : Candidates} {v : ℕ}

namespace Candidates
variable (g : Candidates)

def E (F : R) := p g.r * pderiv g.r F + (1+p g.z) * pderiv g.z F

theorem E_mul (F G : R) : g.E (F*G) = g.E F * G + F * g.E G := by
  rw [E,pderiv_mul,pderiv_mul,E,E]
  ring

theorem E_sum {ι : Type} (s : Finset ι) (F : ι → R) :
    g.E (∑ i ∈ s, F i) = ∑ i ∈ s, g.E (F i) := by
  simp only [E,map_sum,mul_sum,sum_add_distrib]

theorem E_f (σ : Bool) (i : Fin g.m) : g.E (g.f σ i) = g.f σ i := by
  rw [E,g.f_r,g.f_z,g.f_form σ i]
  ring

theorem E_prod (σ : Bool) (s : Finset (Fin g.m)) :
    g.E (∏ i ∈ s, g.f σ i) = s.card * ∏ i ∈ s, g.f σ i := by
  induction s using Finset.induction_on with
  | empty => simp [E]
  | @insert i s hi ih =>
    rw [prod_insert hi,g.E_mul,g.E_f,ih,card_insert_of_notMem hi]
    push_cast
    ring

theorem W_sum (σ : Bool) (i : Fin g.m) :
    g.W σ i = ∑ j ∈ g.others i, ∏ l ∈ (g.others i).erase j, g.f σ l := by
  rw [W,omitAt,product_1]
  simp only [coeff_add,ite_true,coeff_X_zero,zero_add,coeff_X_one,coeff_C,ite_eq_right one_ne_zero,
    add_zero,one_mul]

theorem E_W (σ : Bool) (i : Fin g.m) : g.E (g.W σ i) = ((g.n+1:ℕ):R)*g.W σ i := by
  rw [g.W_sum,g.E_sum,mul_sum]
  exact sum_congr rfl fun j hj => by rw [g.E_prod,card_erase_of_mem hj,g.card_others]; rfl

theorem W_other (σ : Bool) (i : Fin g.m) (hv : g.r < v) (hz : v ≠ g.z) :
    pderiv v (g.W σ i) = 0 := by
  rw [g.W_sum,map_sum]
  exact sum_eq_zero fun _ _ => pd_prod_zero _ _ (fun j => g.f_other σ j hv hz)

theorem weighted_pd (B : Bool → Fin g.m → R) (hv : g.r < v) (hz : v ≠ g.z) :
    pderiv v (g.weighted B) = g.weighted (fun σ i => pderiv v (B σ i)) := by
  simp only [weighted,map_sub,map_sum,pderiv_mul,g.W_other _ _ hv hz,mul_zero,add_zero]

theorem E_weighted (B : Bool → Fin g.m → R) :
    g.E (g.weighted B) = g.weighted (fun σ i => g.E (B σ i)) +
      ((g.n+1:ℕ):R) * g.weighted B := by
  have hs (F G : R) : g.E (F-G) = g.E F - g.E G := by simp only [E,map_sub]; ring
  have hm (σ : Bool) (i : Fin g.m) :
      g.E (B σ i * g.W σ i) =
        g.E (B σ i) * g.W σ i + ((g.n+1:ℕ):R)*(B σ i * g.W σ i) := by
    rw [g.E_mul,g.E_W]
    ring
  simp only [weighted,hs,g.E_sum,hm,sum_add_distrib,← mul_sum]
  ring

theorem weighted_scale (c : R) (B : Bool → Fin g.m → R) :
    g.weighted (fun σ i => c * B σ i) = c * g.weighted B := by
  simp only [weighted,mul_assoc,mul_sub,mul_sum]

theorem large_cost (hv : g.r ≤ v) (ha : v ≠ g.a) (hz : v ≠ g.z) : g.lastCost v = 1 := by
  unfold lastCost price
  split_ifs <;> omega

theorem M_pair {w : ℕ} (hv : g.r < v) (hw : g.r ≤ w) (ha : v ≠ g.a) (hz : v ≠ g.z)
    (ha' : w ≠ g.a) (hz' : w ≠ g.z) (hne : v ≠ w) (σ : Bool) (i : Fin g.m) :
    pderiv w (pderiv v (g.M σ i)) = g.cell (pairAt v w) σ i := by
  have he : g.lastCost v + g.lastCost w = 2 := by
    rw [g.large_cost hv.le ha hz,g.large_cost hw ha' hz']
  exact row_pair g.last_free (g.order σ i) he ha (by have := g.kr; omega) hne

theorem E_M (hv : g.r < v) (ha : v ≠ g.a) (hz : v ≠ g.z) (σ : Bool) (i : Fin g.m) :
    g.E (pderiv v (g.M σ i)) = p g.r * g.cell (pairAt v g.r) σ i := by
  rw [E,g.M_pair hv le_rfl ha hz (g.rz.trans g.za).ne g.rz.ne hv.ne',
    MvPolynomial.pderiv_comm g.z v]
  have he : pderiv g.z (g.M σ i) = 0 := Candidates.no_z_last (g.order ..)
  rw [he,map_zero,mul_zero,add_zero]

end Candidates

namespace Candidates.Run
variable {u : g.Run g.lastCost}

theorem L_pair (ht : u.t = g.m) (v w : ℕ) (hw : g.r ≤ w) (hvw : w < v)
    (ha : v+w < g.a) : g.L (pairAt v w) = 0 := by
  have hk := g.kr
  have hv : g.r < v := by omega
  have haz : v ≠ g.z := by unfold Candidates.z; omega
  have hv' : v ≠ g.a := by omega
  have hh := derivative_absent ht hv hv' haz
  rw [derivative_eq ht,g.weighted_pd _ hv haz] at hh
  rcases hw.eq_or_lt with rfl|hw
  · have he := congrArg g.E hh
    rw [g.E_weighted,hh,mul_zero,add_zero] at he
    simp only [g.E_M hv hv' haz,g.weighted_scale] at he
    have hz : g.E 0 = 0 := by simp [Candidates.E]
    exact (mul_eq_zero.mp (he.trans hz)).resolve_left (MvPolynomial.X_ne_zero g.r)
  have hwz : w ≠ g.z := by unfold Candidates.z; omega
  have he := congrArg (pderiv w) hh
  rw [g.weighted_pd _ hw hwz,map_zero] at he
  simp only [g.M_pair hv hw.le hv' haz (by omega) hwz hvw.ne'] at he
  exact he

theorem L_rule (ht : u.t = g.m) : Rule g (fun f => g.L f = 0) := by
  refine ⟨?_,L_const ht,L_last ht,?_,?_,?_,L_pair ht⟩
  · intro f h hf he
    exact (g.L_congr he).symm.trans hf
  · intro f h hf hh
    rw [g.L_add,hf,hh,add_zero]
  · intro f h hf hh
    rw [g.L_sub,hf,hh,sub_zero]
  intro c f hf
  rw [g.L_scale,hf,mul_zero]

theorem L_diagonal (ht : u.t = g.m) :
    (2:R)*((g.n+2:ℕ):R) * g.L (pairAt g.r g.r) = -pderiv g.r (pderiv g.r u.S) := by
  have hh := (L_rule ht).diagonal
  rw [g.L_sub,g.L_scale,sub_eq_zero] at hh
  rw [mul_comm (2:R),mul_assoc,← L_squared ht,← hh]
  simp only [sc,map_ofNat]

end Candidates.Run


end StanleyM3.Obstruction
