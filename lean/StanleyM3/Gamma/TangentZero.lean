module
public import StanleyM3.Gamma.Variation

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f u' : RTree → R}

namespace Frame
variable (p : Frame g x y q w)
include p

theorem marked_small (h₀ : ∀ z ∈ l+h, Agree (k+1) (f z) 0)
    (h₁ : ∀ z ∈ l+h, Agree k (u' z) 0)
    (hd : ∀ i, Agree q (f (x i)) (f (y i))) (he : ∀ i, Agree q (u' (x i)) (u' (y i))) :
    Agree (w+1) (markOne l h f u') 0 := by
  rw [markOne_sum p.toMatching]
  apply agree_sum_zero
  intro i _
  have hm := g.three
  have hq := p.order
  let T := univ.erase i
  have ht : T.card=m-1 := by simp [T,card_erase_of_mem]
  have hₓ (j) (_ : j ∈ T) := h₀ _ (p.inL j)
  have hy (j) (_ : j ∈ T) := h₀ _ (p.inR j)
  have hc := prod_diff (T:=T) (F:=fun j => f (x j)) (G:=fun j => f (y j))
    (card_pos.mp (by omega)) hₓ hy (fun j _ => hd j)
  have hv := mul_vanish (h₁ _ (p.inL i)) hc
  have hw := mul_vanish (prod_low hy) (he i)
  rw [mul_comm _ (u' (x i)),mul_comm _ (u' (y i))] at hw
  apply agree_sub.mpr
  refine (hv.mono ?_).trans (hw.mono ?_) <;>
    rw [ht] <;> simp only [Nat.mul_add,Nat.mul_one,Nat.sub_mul,one_mul] at * <;> omega

theorem tuned_low (v : ℚ) (t) (ht : t ∈ l+h) : Agree (k+1) (tune k q v t) 0 :=
  tune_low _ (by rw [g.maximal t ht];have := g.short;omega) p.above

theorem tuned_pair (v : ℚ) (i) : Agree q (tune k q v (x i)) (tune k q v (y i)) := by
  apply agree_sub.mp
  apply agree_zero.mpr
  intro n hn
  apply emb_injective
  rw [map_zero]
  change entry n (tune k q v (x i)-tune k q v (y i)) = _
  rw [entry_sub,modulated _ (by rw [g.left _ (p.memL _)];exact p.high.2) p.above,
    modulated _ (by rw [g.right _ (p.memR _)];exact p.high.2) p.above,
    sub_eq_zero]
  have hv := p.delta_low hn i
  exact congrArg (_*·) (sub_eq_zero.mp hv).symm

theorem tuned_value (v : ℚ) : response l h (tone k q v) w = 0 := by
  rw [response,← tune_eq,product,product,list_prod p.left,list_prod p.right]
  have he := prod_diff (T:=(univ : Finset (Fin m))) (F:=tune k q v ∘ x) (G:=tune k q v ∘ y)
    (card_pos.mp (by rw [card_univ,Fintype.card_fin];have := g.three;omega))
    (fun i _ => p.tuned_low v _ (p.inL i)) (fun i _ => p.tuned_low v _ (p.inR i))
    (fun i _ => p.tuned_pair v i)
  rw [card_univ,Fintype.card_fin,Nat.mul_add,Nat.mul_one] at he
  exact layers_agree (agree_sub.mpr he) (by have := p.order;have := g.three;omega)

theorem tuned_selection (v : ℚ) (H : Access g q 0 w) (hf : Supports a q 0 (l+h) (tone k q v)) :
    Agree (w+1) (sel (tune k q v) l (m-1)) (sel (tune k q v) h (m-1)) := by
  have he (i) (hi : i ≤ m) := H.elem_low hf hi
  have hp := first_newton p.toMatching (j:=m-1) (by have := g.three;omega) (by omega)
    (f:=tune k q v) (fun z hz => (p.tuned_low v z hz).mono (by omega))
    (fun i hi => by rw [tune_eq];exact he _ hi)
    (fun i => by rw [tune_eq];exact shifted_powers g H.stage H.cost hf _)
  have hx := hp w (by omega)
  have hn : ((-1:R)^(m-1+1)*(m-1:ℕ)) ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr (by have := g.three;omega))
  rw [p.tuned_moment,layer_zero_mul (by simp [Pure])] at hx
  rw [← agree_sub]
  apply agree_zero.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
  · exact (mul_eq_zero.mp hx.symm).resolve_left hn
  have ht := he (m-1) (by omega)
  rw [← tune_eq] at ht
  exact layers_agree (agree_sub.mpr ht) hi

end Frame

end StanleyM3.Gamma
