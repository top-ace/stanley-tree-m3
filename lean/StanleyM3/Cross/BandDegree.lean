module
public import StanleyM3.Cross.Recover

/-! A coefficient supported below a fixed total mark degree restores
at most that many mark weights. -/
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

variable {N : ℕ}

def MarkBound (a r n : ℕ) (F : R) : Prop :=
  ∀ j t, j+t=n → mix a r j t F = 0

theorem MarkBound.top (h : MarkBound a r (n+1) F) : MarkBound a r n (pderiv a F) := by
  intro i j hij
  exact h (i+1) j (by omega)

theorem MarkBound.next (h : MarkBound a r (n+1) F) : MarkBound a r n (pderiv r F) := by
  intro i j hij
  rw [← mix_comm,mix,← pd_succ]
  exact h i (j+1) (by omega)

theorem paid_shift {D : ℕ → ℕ} (hd : D r = 0) (hh : pderiv r (layer (part D j F) n) ≠ 0) :
    r ≤ n ∧ layer (part D j (pderiv r F)) (n-r) ≠ 0 := by
  rw [Connected.pderiv_layer,part,Pairing.cost_partial,hd,
    ite_eq_left (Nat.zero_le _),Nat.sub_zero] at hh
  split at hh
  · exact ⟨by assumption,hh⟩
  exact (hh rfl).elim

theorem inactive_weight (hx : pderiv a (layer (part (freePrice a k) j F) n)=0)
    (hz : pderiv (a-k) (layer (part (freePrice a k) j F) n)=0)
    (hn : layer (part (freePrice a k) j F) n ≠ 0) : n = j := by
  have h₀ := price_inactive hx hz 0
  have hv : ∀ G : R, cost (freePrice a k) (part (freePrice a k) j G) =
      C (part (freePrice a k) j G)*X^j := by
    intro G
    clear hx hz hn h₀
    induction G using MvPolynomial.induction_on generalizing j with
    | C b =>
      cases j <;> simp [part,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
    | add F G hf hg =>
      rw [show part (freePrice a k) j (F+G) =
        part (freePrice a k) j F+part (freePrice a k) j G by simp [part],
        map_add,map_add,hf,hg,add_mul]
    | mul_X G i ih =>
      unfold part at *
      rw [Pairing.cost_mul_p]
      split
      · next h =>
        rw [map_mul,ih,cost_p,map_mul,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel h]
      simp
  have ht : cost (freePrice a k) (layer (part (freePrice a k) j F) n) =
      C (layer (part (freePrice a k) j F) n)*X^j := by
    rw [part,(cost_graded _).comm]
    exact hv _
  change cost (freePrice a k) _ = _ at h₀
  rw [ht,layer_pure] at h₀
  exact ((congrArg natDegree h₀).trans (natDegree_C_mul_X_pow _ _ hn)).symm.trans
    (natDegree_C_mul_X_pow _ _ hn)

theorem price_degree (hp : 0 < a) (hk : 0 < k) (hm : MarkBound a (a-k) N F)
    (hn : layer (part (freePrice a k) j F) n ≠ 0) : n ≤ j+(N-1)*a := by
  induction N generalizing n F with
  | zero =>
    have h₀ : F = 0 := hm 0 0 rfl
    simp [h₀,part,layer] at hn
  | succ N ih =>
    rw [Nat.add_sub_cancel]
    by_cases e : N=0
    · subst N
      have hx : pderiv a F=0 := hm 1 0 rfl
      have hz : pderiv (a-k) F=0 := hm 0 1 rfl
      have ha : pderiv a (layer (part (freePrice a k) j F) n)=0 :=
        Classical.byContradiction fun h => (paid_shift (price_a a k) h).2 (by simp [hx,part,layer])
      have hb : pderiv (a-k) (layer (part (freePrice a k) j F) n)=0 :=
        Classical.byContradiction fun h => (paid_shift (price_last hp hk 0) h).2 (by simp [hz,part,layer])
      rw [inactive_weight ha hb hn,zero_mul,add_zero]
    have hv : (N-1)*a+a=N*a := by rw [← Nat.succ_mul,show (N-1).succ=N by omega]
    by_cases ha : pderiv a (layer (part (freePrice a k) j F) n)=0
    · by_cases hz : pderiv (a-k) (layer (part (freePrice a k) j F) n)=0
      · rw [inactive_weight ha hz hn];omega
      have ht := (paid_shift (show freePrice a k (a-k)=0 from price_last hp hk 0) hz)
      have := ih hm.next ht.2
      omega
    have ht := paid_shift (price_a a k) ha
    have := ih hm.top ht.2
    omega


theorem controlled_band (hp : 0 < a) (hk : 0 < k) (hm : MarkBound a (a-k) N F)
    (hl : Agree ((N-1)*a+d+1) F 0) (hj : j ≤ d+a) :
    Band ((N-1)*a+d) a (part (freePrice a k) j F) := by
  refine ⟨part_interval _ _ hl,natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro n hn
  by_contra he
  have hh := price_degree hp hk hm (j:=j) (n:=n) he
  omega

end StanleyM3.Cross
