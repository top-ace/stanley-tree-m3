module
public import StanleyM3.Three.Select
public import StanleyM3.Disjoint.Linear

/-! The first two power sums at the leading cost. Newton's identity
lets us read mixed moments directly from the two root columns. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open HighCol (At)

theorem mark_tails (hh : ∀ x ∈ l, x.order = a) :
    mark a (forest l) = linProd tailQ (fun _ => 1) l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd]
  | cons x l ih =>
    rw [forest_cons,map_mul,marked_Q (hh _ (by simp)),lin_cons,map_one,mul_one,add_comm,
      ih (by intro x hx; exact hh _ (by simp [hx]))]

theorem core_sel (q : Alpha a 3 s c k l h u v) (hi : i ≤ 3) :
    coreCol a l h i = sel tailQ l (3-i) - sel tailQ h (3-i) := by
  rw [coreCol,M3.core,map_sub,mark_tails q.left,mark_tails q.right,coeff_sub,
    lin_sel _ _ (hi.trans_eq q.lenL.symm),lin_sel _ _ (hi.trans_eq q.lenR.symm),q.lenL,q.lenR]

theorem constant_bracket {K : Type} [AddCommGroup K] (q : Alpha a 3 s c k l h u v) (A : K) :
    bracket l h (fun _ => A) = 0 := by simp [bracket,q.lenL,q.lenR]

theorem linear_row (q : Alpha a 3 s c k l h u v) :
    bracket l h Q = coreCol a l h 2 := by
  rw [bracket_eq (g := fun x => tailQ x + p a)
    (fun x hx => by rw [tailQ,q.maximal _ hx,sub_add_cancel]),
    Disjoint.bracket_add,constant_bracket q,add_zero,core_sel q (by decide)]
  change _ = sel _ _ 1 - sel _ _ 1
  rw [sel_one,sel_one];rfl

def sumShift (a : ℕ) (l h : Multiset RTree) : R := (l.map tailQ).sum + (h.map tailQ).sum + 2*p a

theorem square_row (q : Alpha a 3 s c k l h u v) :
    bracket l h (fun x => x.Q^2) = coreCol a l h 2 * sumShift a l h - 2 * coreCol a l h 1 := by
  rw [bracket_eq (g := fun x => tailQ x^2 + (2*p a)*tailQ x + p a^2)
    (fun x hx => by rw [tailQ,q.maximal _ hx];ring),Disjoint.bracket_add,constant_bracket q,
    add_zero,Disjoint.bracket_add,bracket_mul,core_sel q (by decide),core_sel q (by decide)]
  simp only [show 3-2=1 by decide,show 3-1=2 by decide,sel_one,bracket,sumShift,mul_sub,
    sel_two]
  ring

namespace Stripped
variable (V : Stripped q r z S x w t G N)
include V

theorem core_low (i : ℕ) : X^w ∣ free S (coreCol a l h i) := by
  have he := remove_minor q.toPair (free_graded S) V.precision i
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [coreCol,← Front.main_direct q]
  exact X_pow_dvd_iff.mp he _ hj

theorem first_row : At (free S (bracket l h Q)) w (p r ^ t * N 2) := by
  rw [linear_row q]
  exact ⟨V.core_low 2,V.core 2⟩

theorem second_row :
    At (free S (bracket l h (fun x => x.Q^2))) w
      (p r ^ t * (N 2 * (free S (sumShift a l h)).coeff 0 - 2*N 1)) := by
  rw [square_row q,map_sub,map_mul,map_mul,map_ofNat]
  refine ⟨dvd_sub (dvd_mul_of_dvd_left (V.core_low 2) _) (dvd_mul_of_dvd_right (V.core_low 1) _),?_⟩
  rw [coeff_sub,edge _ _ (V.core_low 2),← map_ofNat C 2,coeff_C_mul,V.core 2,V.core 1]
  ring

end Stripped

end StanleyM3.Three

