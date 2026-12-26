module
public import StanleyM3.Obstruction.LastEuler

/-! The coefficient of the empty monomial in the other variables.
Here X is y = 1 + z and Y is U. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv constantCoeff)
open scoped Polynomial.Bivariate

variable {g : Candidates} {w : Window} {v : ℕ}

def atPair (w : Window) : R →+* ℚ[X][Y] := constantCoeff.comp (gather w 1)

theorem atPair_apply (w : Window) (F : R) : atPair w F = (gather w 1 F).coeff 0 := rfl
theorem atPair_subst (w : Window) (F : R) :
    atPair w (subst w.a (-factor w w.ε) F) = atPair w F := by
  rw [atPair_apply,gather_subst,atPair_apply]

theorem atPair_rat (w : Window) (a : ℚ) : atPair w (sc a) = C (C a) := by
  rw [atPair,RingHom.comp_apply,gather_rat,MvPolynomial.constantCoeff_C]

theorem atPair_k (w : Window) : atPair w (p w.k) = 1 := by
  rw [atPair,RingHom.comp_apply,gather_k,map_one]

theorem atPair_r (w : Window) : atPair w (p w.r) = Y := by
  rw [atPair,RingHom.comp_apply,gather_r,MvPolynomial.constantCoeff_C,inv_one,map_one,map_one,one_mul]

theorem atPair_z (w : Window) : atPair w (p (w.a-w.k)) = C (X-1) := by
  rw [atPair,RingHom.comp_apply,gather_z,MvPolynomial.constantCoeff_C]

theorem atPair_a (w : Window) : atPair w (p w.a) = C (x₀ w.ε) := by
  rw [atPair,RingHom.comp_apply,gather_apply,rootMap_x]
  simp [channel,projectPair]

theorem atPair_other (w : Window) (ha : v ≠ w.a) (hz : v ≠ w.a-w.k)
    (hk : v ≠ w.k) (hr : v ≠ w.r) : atPair w (p v) = 0 := by
  rw [atPair,RingHom.comp_apply,gather_apply,rootMap_fixed w ha hz,channel,projectPair_X,
    ite_eq_right hk,ite_eq_right hr,MvPolynomial.constantCoeff_X]

theorem atPair_pd_var (w : Window) (v : ℕ) :
    atPair w (pderiv w.r (p v)) = derivative (atPair w (p v)) := by
  by_cases hr : v = w.r
  · subst v; rw [atPair_r,derivative_X,p,MvPolynomial.pderiv_X_self,map_one]
  rw [show pderiv w.r (p v) = 0 from MvPolynomial.pderiv_X_of_ne hr,map_zero]
  by_cases ha : v = w.a
  · rw [ha,atPair_a,derivative_C]
  by_cases hz : v = w.a-w.k
  · rw [hz,atPair_z,derivative_C]
  by_cases hk : v = w.k
  · rw [hk,atPair_k,derivative_one]
  rw [atPair_other w ha hz hk hr,map_zero]

theorem atPair_pd (w : Window) (F : R) :
    atPair w (pderiv w.r F) = derivative (atPair w F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.pderiv_C,map_zero,atPair_rat,derivative_C]
  | add F G hF hG => rw [map_add,map_add,hF,hG,map_add,map_add]
  | mul_X F v hF =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,hF,atPair_pd_var,
      map_mul,derivative_mul]

theorem empty_eligible (w : Window) : eligible w 0 := ⟨⟨rfl,rfl⟩,rfl,rfl⟩

namespace Candidates.Run
variable (u : g.Run g.lastCost)

theorem pair_S : atPair u.w u.S = atPair u.w u.output := by
  rw [S,atRoot,← u.factor_eq]
  exact atPair_subst u.w _

theorem pair_Tdot : atPair u.w u.Tdot = atPair u.w (pderiv g.a u.output) := by
  rw [Tdot,atRoot,← u.factor_eq]
  exact atPair_subst u.w _

theorem pair_f (σ : Bool) (i : Fin g.m) : atPair u.w (g.f σ i) =
    C (C (g.last σ i)) * Y + C (C (g.b i)*X) := by
  rw [g.f_form,map_add,map_mul,map_mul,map_add,map_one,map_mul,atPair_rat,atPair_rat]
  change C (C _) * (atPair u.w (p u.w.k) * (1+atPair u.w (p (u.w.a-u.w.k)))) +
    C (C _) * atPair u.w (p u.w.r) = _
  rw [atPair_k,atPair_z,atPair_r,one_mul,map_sub,map_one,map_mul]
  ring

theorem pair_book (ht : u.t = g.m) (j : ℕ) (hw : u.w.k*(u.w.n+2) < original u.w 0 g.m j)
    (hs : ((atPair u.w u.S).coeff j).natDegree ≤ u.w.n+2) :
    Book u.w (original u.w 0 g.m j) ((atPair u.w u.S).coeff j) ((atPair u.w u.Tdot).coeff j) := by
  rw [u.pair_S] at hs ⊢
  rw [u.pair_Tdot]
  exact (u.signal g.last_direction.k g.last_direction.r).book (empty_eligible u.w)
    (m := g.m) (by rw [map_zero,zero_add,ht]) (β := 1) one_ne_zero hw hs

theorem pair_M_coeff (σ : Bool) (i : Fin g.m) (j : ℕ) :
    (atPair u.w (g.M σ i)).coeff j =
      if j ≤ 2 then C ((g.M σ i).coeff (tag g.k g.r 0 (2-j) j)) else 0 := by
  have hx := g.order σ i
  have hz : pderiv (u.w.a-u.w.k) (g.M σ i) = 0 := Candidates.no_z_last hx
  have hm : Block u.w (g.M σ i) := by
    refine block_of_derivatives ?_ (row_no_x _ _ hx) ?_ ?_
    · exact M3.part_upper _ _ (tail_bound hx)
    · rw [hz,map_zero]
    rw [hz,map_zero]
  have hc := (u.signal g.last_direction.k g.last_direction.r).unit
  have hh : HasCost g.lastCost 2 (g.M σ i) := cost_part _ _ _
  rw [atPair_apply,hc.channel_coeff hh (empty_eligible u.w) (m := 2)
    (by rw [map_zero,zero_add])]
  rw [inv_one,one_pow,map_one,one_mul]
  split
  · exact hm.fixed (empty_eligible u.w) (by omega)
  rfl

end Candidates.Run

namespace Candidates.Run
variable (u : g.Run g.lastCost)

theorem pair_M_top (σ : Bool) (i : Fin g.m) :
    (atPair u.w (g.M σ i)).coeff 2 = C (pairAt g.r g.r (g.branch σ i)) := by
  rw [u.pair_M_coeff,ite_eq_left le_rfl,tag,Nat.sub_self,Finsupp.single_zero,zero_add,zero_add,
    show (2:ℕ) = 1+1 by rfl,Finsupp.single_add]
  exact congrArg C (row_coeff_pair g.lastCost (g.order σ i)
    (i := g.r) (j := g.r) (t := 2) (by rw [g.last_direction.r]) (g.rz.trans g.za).ne)

theorem pair_pd (F : R) : atPair u.w (pderiv g.r F) = derivative (atPair u.w F) :=
  atPair_pd u.w F

theorem pair_L_diagonal (ht : u.t = g.m) :
    (2:ℚ[X][Y])*((g.n+2:ℕ):ℚ[X][Y]) * atPair u.w (g.L (pairAt g.r g.r)) =
      -derivative (derivative (atPair u.w u.S)) := by
  have he := congrArg (atPair u.w) (L_diagonal ht)
  rwa [map_mul,map_mul,map_ofNat,map_natCast,map_neg,u.pair_pd,u.pair_pd] at he

end Candidates.Run


end StanleyM3.Obstruction
