module
public import StanleyM3.Cross.PairedAction

/-! A two-anchor variation bootstraps its contact precision using its
own product rule. Every new step costs one and gains the contact with
the second anchor, until a lower total mark degree could enter. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (CostLow Op)
variable {D : Op} {t : Fin m}

def Attached (x : Fin m → RTree) (k : ℕ) (D : Op) (b : Fin m) (n : ℕ) :=
  ∀ i : Fin m,i ≠ b → Agree (n + heights k x i b) (D (x i).Q) 0

variable (q : Opening a m s c k w H l h u v x y) (hd : Joint a k x y D)
  (hb : D (x b).Q=0) (ht : D (x t).Q=0) (htb : t ≠ b)
  (hl : Agree ((m-2)*a+d+1) (D (core l h)) 0)
include q hd hb hl

theorem Joint.recover (hv : Attached x k D b n) (hw : w+n ≤ d+a+1) :
    CostLow (freePrice a k) (w+n) (D (core l h)) := by
  apply q.recover b
  · apply q.anchor hd.toAction hb
    · intro j
      rw [← hd.paired]
      exact ⟨hd.top_fixed j,hd.mark_fixed j⟩
    intro j
    rw [← hd.paired]
    by_cases hj : j=b
    · rw [hj,hb];exact Agree.refl _ _
    rw [q.node_rank,ite_eq_right hj,heights_symm]
    exact (hv j hj).mono (by omega)
  intro j hj
  refine ⟨(m-1-1)*a+d, controlled_band q.pos q.positive (hd.bound q) ?_ (by omega)⟩
  rwa [show m-1-1=m-2 by omega]

include ht htb

theorem Joint.gain (hv : Attached x k D b n) (hw : w+n ≤ d+a+1)
    (hib : i ≠ b) (hit : i ≠ t) :
    Agree (n + heights k x i b + heights k x i t) (D (x i).Q) 0 := by
  have hs := hd.recover q hb hl hv hw
  have hu (j) : Agree n (D (x j).Q) 0 := by
    by_cases hj : j=b
    · rw [hj,hb];exact Agree.refl _ _
    exact (hv j hj).mono (by omega)
  exact q.two_zero (U:=fun j => D (x j).Q) (hd.dual q hs hu)
    hb ht htb.symm hib hit (by omega)

theorem Joint.raise (hv : Attached x k D b 0) (hw : w+n ≤ d+a+1) : Attached x k D b n := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro i hib
    by_cases hit : i=t
    · rw [hit,ht];exact Agree.refl _ _
    have hp := q.hpos.trans_le (q.between hit).1
    have hh := hd.gain q hb ht htb hl (ih (by omega)) (by omega) hib hit
    exact hh.mono (by omega)

theorem Joint.improved (hv : Attached x k D b 0) (hib : i ≠ b) (hit : i ≠ t) :
    Agree (d+a+1-w + heights k x i b + heights k x i t) (D (x i).Q) 0 := by
  have ha := q.aw
  have hw : w+(d+a+1-w) ≤ d+a+1 := by omega
  exact hd.gain q hb ht htb hl (hd.raise q hb ht htb hl hv hw) hw hib hit

end StanleyM3.Cross
