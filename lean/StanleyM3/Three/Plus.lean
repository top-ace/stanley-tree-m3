module
public import StanleyM3.Three.CenterSquare
public import StanleyM3.Disjoint.Cancel

/-! The sign identity and the strict bound 2σ < e. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)

def plusSum (P : Record q) (e : ℕ) (D : Deck 3 l h) :=
  ∑ i, C (leadD P D i) * variation P e D i

theorem cancel_x {K : Type} [CommRing K] [IsDomain K] {F : K[X]}
    (he : X^(n+i) ∣ X^n * F) : X^i ∣ F := by
  rw [pow_add] at he
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp he

theorem split_square (P : Record q) (e : ℕ) (D : Deck 3 l h) (i : Fin 3) :
    pathSquare P e D i (D.left i)-pathSquare P e D i (D.right i) =
      (variation P e D i)^2 * ((P.L (D.left i))^2-(P.L (D.right i))^2) +
        (P.L (D.left 0))^2 *
          ((X^e*C (P.γ (D.left i)))^2-(X^e*C (P.γ (D.right i)))^2) -
        (2*X^e*(P.L (D.left 0))^2) * (C (leadD P D i) * variation P e D i) := by
  rw [pathSquare,pathSquare,leadD,map_sub]
  ring

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem plus_centered : Close (w+1) (C (2*read z G)*X^w)
    ((2*X^e*(P.L (D.left 0))^2) * plusSum P e D) := by
  have hh := T.square_test
  simp_rw [split_square] at hh
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,add_sub_right_comm] at hh
  exact T.square_front.symm.trans ((dvd_add_left
    (dvd_mul_of_dvd_right T.square_back _)).mp hh)

theorem plus_weighted :
    Close (2*σ+1) (C (read z G) * X^(2*σ)) ((P.L (D.left 0))^2*plusSum P e D) := by
  have hh := T.plus_centered
  rw [T.crit_order,Close,map_mul,map_ofNat,pow_add _ e,
    show ∀ A B L : Series, (2*A)*(X^e * B) - 2*X^e*L*plusSum P e D =
      2*(X^e*(A*B - L*plusSum P e D)) by intros;ring,add_assoc] at hh
  exact cancel_x (cancel_two hh)

theorem plus : Close (2*σ+1) (plusSum P e D) (C (read z G)*X^(2*σ)) := by
  let F := (P.L (D.left 0))^2
  have he : F.coeff 0 = 1 := by unfold F;rw [sq,Obstruction.mul_0,Record.L,path_zero];simp
  have hh : Close 1 1 F := Close.of_coeff fun i hi => by rw [show i=0 by omega,he];simp
  have hi := hh.times (dvd_mul_left (X^(2*σ)) (C (read z G)))
  rw [one_mul,add_comm 1] at hi
  exact (T.plus_weighted.symm.trans hi).cancel (he.trans_ne one_ne_zero)

theorem plus_low : X^(2*σ) ∣ plusSum P e D :=
  (T.plus.mono (Nat.le_succ _)).dvd (dvd_mul_left _ _)

theorem plus_coeff : (plusSum P e D).coeff (2*σ) = read z G := by
  rw [T.plus.coeff (Nat.lt_succ_self _),coeff_C_mul_X_pow,ite_eq_left rfl]

theorem variation_degree (i : Fin 3) : (variation P e D i).natDegree < e := by
  have hx := T.index.left_all
  have he (i) : (geom (P.new e (D.left i)).P).natDegree < e :=
    (geom_P_degree _).trans_eq
      ((T.next.actual (by have := T.room.outer;omega) (hx i)).upper_order T.next.pos)
  rw [variation,curves,names,names,T.next.corrected_difference T.trail T.room.outer (hx i) (hx 0)]
  exact (natDegree_sub_le ..).trans_lt (max_lt (he i) (he 0))

theorem short_new : 2*σ<e := by
  have he : (plusSum P e D).natDegree ≤ e-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_le ..).trans (by have := T.variation_degree i;omega)
  have hh := le_natDegree_of_ne_zero (T.plus_coeff.trans_ne T.row.ne)
  have := T.next.pos
  omega

theorem short_weight : w < 2*e := by have := T.short_new;have := T.crit_order;omega

end TripleFrame
end StanleyM3.Three
