module
public import StanleyM3.Many.Quiet
public import StanleyM3.Many.TopSlice
@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable (q : Sheet d e u A A' E B B' Z J ρ)
include q

theorem Sheet.get_term : ∃ i k t, 0<k ∧ k≤e ∧ Term k (B i-B' i) t ∧ t ≠ 0 := by
  obtain ⟨i,hi⟩ := q.wrong
  have hn : ¬Van (e+1) (B i-B' i) := by
    intro h
    have hd : 0<d := by have := q.wide;omega
    have hf := h.sub ((show Van (d+e) _ from q.attach i).down (show e+1 ≤ d+e by omega))
    rw [sub_sub_cancel] at hf
    exact hi ((hf.cancel_unit (q.z_unit i)).kill ((q.short i).trans_lt (by omega)))
  obtain ⟨k,t,hk,ht⟩ := first_term (show B i-B' i ≠ 0 from fun h => hn (h.symm ▸ Van.zero _))
  have hl := hk.le ht (show Van 1 _ by rw [Van,pow_one]; exact q.common i i)
  refine ⟨i,k,t,hl,?_,hk,ht⟩
  exact le_of_not_gt (fun h => hn (hk.low.down h))

theorem Sheet.rejoin (h : i ≠ j) {t : ℚ} (hk : k≤e) (ht : t ≠ 0)
    (hs : Term k (B i-B' i) t) (hp : Van (ρ i j+1+k) ((B i-B' i)+(B j-B' j))) : False := by
  have hu := q.low
  have ⟨h₁,h₂⟩ := q.between i j h
  have hv := (show Van (d+e) _ from q.attach i).add (show Van (d+e) _ from q.attach j)
  rw [sub_add_sub_comm] at hv
  have hz := hp.sub (hv.down (by omega))
  rw [sub_sub_cancel] at hz
  have h₃ : Term k (Z i*J i) t :=
    hs.replace ((show Van (d+e) _ from q.attach i).symm.down (by omega))
  have h₄ := h₃.low.cancel_unit (q.z_unit _)
  have h₅ := (coeff_low_mul h₄ (q:=Z i)).symm.trans h₃.coeff
  have h₆ := right_ne_zero_of_mul (h₅.trans_ne ht)
  have hl := q.z_order i j h
  have h₇ := (show Van (ρ i j) _ from hl.1).term.mul h₄.term
  have h₈ : e < ρ i j+k := by
    have := hs.le ht (show Van 1 _ by rw [Van,pow_one]; exact q.common i i)
    omega
  have ha := (hz.down (show ρ i j+k≤ρ i j+1+k by omega)).sub h₇.low
  rw [show Z i*J i+Z j*J j-(Z i-Z j)*J i=Z j*(J i+J j) by ring] at ha
  have hb := (ha.cancel_unit (q.z_unit _)).kill
    ((natDegree_add_le ..).trans_lt ((max_le (q.short _) (q.short _)).trans_lt h₈))
  rw [show Z i*J i+Z j*J j=(Z i-Z j)*J i+Z j*(J i+J j) by ring,hb,mul_zero,add_zero] at hz
  have hh := h₇.le (mul_ne_zero hl.2 h₆) hz
  omega

end StanleyM3.Many
