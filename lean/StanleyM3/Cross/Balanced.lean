module
public import StanleyM3.Cross.Noncol

/-! Linear algebra for moment estimates. Index r means that powers
0 through m−r−1 are available. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (WeightAt)
variable {m H n d e r j : ℕ} {b t i : Fin m}
  {L A U V W : Fin m → R} {F G : R}

def Bal (H n r : ℕ) (L U : Fin m → R) : Prop :=
  ∀ j, j+r < m → Agree (n+j*H) (∑ i,U i*L i^j) 0

theorem Bal.scale (h : Bal H n r L U) (hF : Agree d F 0) :
    Bal H (n+d) r L (fun i => U i*F) := by
  intro j hj
  have he := (h j hj).vanish_mul hF
  rw [sum_mul,add_right_comm] at he
  simp_rw [mul_right_comm _ _ F] at he
  exact he

theorem Bal.add (h : Bal H n r L U) (g : Bal H n r L V) :
    Bal H n r L (fun i => U i+V i) := by
  intro j hj
  simp only [add_mul,sum_add_distrib]
  exact (h _ hj).vanish_add (g _ hj)

theorem Bal.sub (h : Bal H n r L U) (g : Bal H n r L V) :
    Bal H n r L (fun i => U i-V i) := by
  intro j hj
  simp only [sub_mul,sum_sub_distrib]
  simpa using (h _ hj).sub (g _ hj)

theorem Bal.weaken (h : Bal H n r L U) (hn : d ≤ n) (hr : r ≤ e) :
    Bal H d e L U := fun j hj => (h j (by omega)).mono (by omega)

theorem Bal.shift (h : Bal H n r L U) : Bal H (n+H) (r+1) L (fun i => U i*L i) := by
  intro j hj
  have he := h (j+1) (by omega)
  rw [Nat.succ_mul,← Nat.add_assoc,add_right_comm] at he
  simp only [pow_succ',← mul_assoc] at he
  exact he

theorem Bal.few (h : Bal H n r L U)
    (hl : ∀ i, WeightAt (L i) H (A i)) (ha : Function.Injective A)
    (S : Finset (Fin m)) (hs : S.card ≤ m-r) (hz : ∀ i ∉ S,U i=0) (b : Fin m) :
    Agree n (U b) 0 :=
  weighted_few ha hs hz (c:=fun _ => 1) (r:=fun j => j*H) (M:=fun j i => L i^j)
    (fun _ _ => one_ne_zero)
    (fun j _ i => by rw [one_mul];exact weight_pow (hl i) j)
    (fun j hj => h j (by omega)) b

theorem Bal.linear (h : Bal H (n+e) 1 L U) (g : Bal H (d+e) 1 L V)
    (hl : ∀ i, WeightAt (L i) H (A i)) (ha : Function.Injective A)
    (hu : Agree n (U b) 0) (hv : Agree d (V b) 0) (i : Fin m) :
    Agree (n+d+e) (U i*V b) (V i*U b) := by
  have hh := h.scale hv
  have hg := g.scale hu
  rw [show n+e+d=n+d+e by omega] at hh
  rw [show d+e+n=n+d+e by omega] at hg
  exact agree_sub.mp ((hh.sub hg).few hl ha (univ.erase b) (by simp)
    (fun j hj => by simp at hj;subst j;ring) i)

theorem Bal.affine (h : Bal H (n+e) 1 L U)
    (g : Bal H (n+d+e) 2 L (fun i => U i*V i))
    (hl : ∀ i, WeightAt (L i) H (A i)) (ha : Function.Injective A)
    (hU : ∀ i, Starts n (U i)) (hV : ∀ i, Agree d (V i) 0)
    (hb : L b=0) (t i : Fin m) :
    Agree (d+e+H) ((V i-V b)*L t) ((V t-V b)*L i) := by
  by_cases ht : b=t
  · subst t
    rw [hb,sub_self,mul_zero,zero_mul]
    exact Agree.refl _ _
  have h₁ := (h.scale (hV b)).weaken (show n+d+e ≤ n+e+d by omega) (show 1 ≤ 2 by omega)
  have h₂ := (g.sub h₁).scale (hl t).low
  have h₃ := h.shift.scale (show Agree d (V t-V b) 0 by simpa using (hV t).sub (hV b))
  rw [show n+e+H+d=n+d+e+H by omega] at h₃
  have h₄ := (h₂.sub h₃).few hl ha ((univ.erase b).erase t)
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ht,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega) (by
      intro j hj
      simp at hj
      have he : j=t ∨ j=b := by tauto
      rcases he with rfl|rfl
      · ring
      rw [hb];ring) i
  apply agree_sub.mp
  apply cancel_weight (hU i)
  rw [show d+e+H+n=n+d+e+H by omega]
  convert h₄ using 1
  ring


theorem Bal.cancel (h : Bal H (n+d) r L (fun i => U i*F)) (hf : Starts d F) :
    Bal H n r L U := by
  intro j hj
  have he := h j hj
  simp_rw [mul_right_comm _ F,← sum_mul] at he
  rw [add_right_comm] at he
  exact cancel_weight hf he

theorem zero_bal (h : ∀ i, Agree n (U i) 0) (hL : ∀ i, Agree H (L i) 0) (r : ℕ) :
    Bal H n r L U := by
  intro j _
  apply agree_sum_zero
  intro i _
  exact (h i).vanish_mul ((hL i).pow_zero j)

theorem Bal.cross {T : Fin m → R} (h : Bal H (n+e) 1 L U) (g : Bal H (d+e) 1 L V)
    (hl : ∀ i, WeightAt (L i) H (A i)) (ha : Function.Injective A)
    (hu : Starts n (U b)) (hv : Agree d (V b) 0) (ht : ∀ i, Agree n (T i) 0)
    (h₁ : Bal H (n+n+e) 2 L (fun i => U i*T i))
    (h₂ : Bal H (n+d+e) 2 L (fun i => U i*W i + V i*T i)) :
    Bal H (n+d+e) 2 L (fun i => U i*W i) := by
  have h₃ := h₂.scale hu.1
  have h₄ := h₁.scale hv
  rw [show n+n+e+d=n+d+e+n by omega] at h₄
  have h₅ := zero_bal (U:=fun i => (U i*V b-V i*U b)*T i)
    (fun i => (agree_sub.mpr (h.linear g hl ha hu.1 hv i)).vanish_mul (ht i))
    (fun i => (hl i).low) 2
  apply Bal.cancel (U:=fun i => U i*W i) _ hu
  convert (h₃.sub h₄).add h₅ using 1
  funext i
  ring

end StanleyM3.Cross
