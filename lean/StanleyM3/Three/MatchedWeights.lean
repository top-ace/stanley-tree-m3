module
public import StanleyM3.Three.MatchedTrio

/-! Detect the first paired difference of a normalized old mark.
Multiplication by any column agreeing across the pairs to order j
gives an equation on the left entries alone to the required order. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open Obstruction (skipCost skipCost_coeff skipCost_restore)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {w : Trio R[X]} {f g : RTree → R[X]}

def plusSide (D : Deck 3 l h) (f : RTree → R) (i : Fin 3) := wt (f (D.left i))

theorem close_wt (he : Agree n A B) : Close n (wt A) (wt B) := by
  rw [Close,← map_sub]
  exact agree_iff.mp he

theorem MatchedTrio.contra (hp : MatchedTrio p D) (hq : Quiet p G)
    (hu : ∃ i, (w i).coeff 0 ≠ 0) (h₀ : Against p.d w (fun _ => 1))
    (hr : Against p.d w (plusSide D (markRow p.b)))
    (hz : Against p.d w (plusSide D (followMark p))) : False := by
  let A := routeProduct (p.b-p.d) (D.left 0)
  have ha : (wt A).coeff 0 ≠ 0 := (route_zero _ _).trans_ne one_ne_zero
  have hh (i) : D.left i ∈ l+h := by simp [D.left_mem]
  apply hp.obstruction hu h₀
  · apply Against.unscale ha
    apply hr.same
    intro i
    rw [← map_mul]
    exact close_wt (mark_approx hq.trail (hh 0) (hh i)).symm
  apply Against.unscale ha
  apply ((hr.scale (wt G)).minus hz).same
  intro i
  have he := close_wt (hq.corrected_approx (hh 0) (hh i)).symm
  rw [corrected,map_sub,map_mul,map_mul,map_mul,alpha_weight] at he
  rw [weighted,plusSide,plusSide]
  convert he using 1
  unfold A segmentP
  ring

def jump (D : Deck 3 l h) (f : RTree → R[X]) (i : Fin 3) :=
  f (D.left i)-f (D.right i)

def weights (D : Deck 3 l h) (f : RTree → R[X]) (n : ℕ) (i : Fin 3) :=
  skipCost n (jump D f i)

theorem jump_sum (D : Deck 3 l h) (f : RTree → R[X]) :
    ∑ i, jump D f i = bracket l h f := by
  rw [bracket,list_sum D.listL,list_sum D.listR,← sum_sub_distrib]
  rfl

theorem weight_eq (he : ∀ i, X^n ∣ jump D f i) (i : Fin 3) :
    jump D f i = X^n * weights D f n i := (skipCost_restore (he i)).symm

theorem weighted_transfer (he : ∀ i, X^n ∣ jump D f i)
    (hg : ∀ i, X^(n+d) ∣ jump D g i)
    (hm : X^(n+d) ∣ bracket l h (fun z => f z * g z)) :
    Against d (weights D f n) (fun i => g (D.left i)) := by
  have hv : X^(n+d) ∣ ∑ i, jump D g i * f (D.right i) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hg i) _
  rw [← jump_sum] at hm
  have hh := dvd_sub hm hv
  rw [← sum_sub_distrib] at hh
  have hs (i) : jump D (fun z => f z*g z) i - jump D g i * f (D.right i) =
      X^n * (g (D.left i) * weights D f n i) := by
    rw [mul_left_comm,← weight_eq he i]
    unfold jump
    ring
  rw [Finset.sum_congr rfl (fun i _ => hs i),← mul_sum,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero n (X_ne_zero : (X:R[X]) ≠ 0))] at hh
  exact hh

theorem against_unit (he : ∀ i, X^n ∣ jump D f i)
    (hm : X^(n+d) ∣ bracket l h f) :
    Against d (weights D f n) (fun _ => 1) := by
  exact weighted_transfer (g := fun _ => 1) he (fun _ => by simp [jump]) (by simpa using hm)

end StanleyM3.Three

