module
public import StanleyM3.Conic.OddMoments

/-! Newton identities turn the mixed powers into the two divisibility
bounds of a projective grid. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Conic
open Finset Polynomial Many
open scoped Classical
variable {m n k p q r f N Δ : ℕ} {i j : Fin m}

open Moments (power rootsPoly elem)
variable {x d y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}


def Bounds (x d : Fin m → T) (f n : ℕ) : Prop :=
  ∀ p q,p+q≤m → Van (if p+q<m then f+n else f) (mixed x d p q)

theorem power_expansion (x d : Fin m → T) (a b : T) (k : ℕ) :
    power (line x d a b) k-power (line x (-d) a b) k =
      ∑ r ∈ range (k+1), (a^r*b^(k-r)*k.choose r)*mixed x d (k-r) r := by
  simp only [power,line,Pi.neg_apply,add_pow,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [mixed,mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_pow,mul_pow,mul_pow];ring

theorem projected (h : Bounds x d f n) (a b : T) (hk : k≤m) :
    Van (if k<m then f+n else f) (power (line x d a b) k-power (line x (-d) a b) k) := by
  rw [power_expansion]
  apply Van.sum
  intro r hr
  have he : k-r+r=k := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hr))
  have hh := h (k-r) r (he.le.trans hk)
  rw [he] at hh
  exact hh.left _

theorem power_zero_cost (hp : ∀ r≤m,Van f (power y r-power z r)) :
    Van f ((rootsPoly y-rootsPoly z).eval 0) := by
  by_cases hf : f=0
  · rw [hf];exact Van.bottom _
  have hne : (1:TaylorRing f) ≠ 0 := by
    rw [← map_one (Many.trunc f),← map_zero (Many.trunc f),Ne,trunc_eq,sub_zero]
    intro ht
    have hx := ht.at_zero (Nat.pos_of_ne_zero hf)
    simp at hx
  let : Nontrivial (TaylorRing f) := ⟨1,0,hne⟩
  have h (r) (hr : r≤m) :
      power (fun i => Many.trunc f (y i)) r = power (fun i => Many.trunc f (z i)) r := by
    rw [← pow_trunc,← pow_trunc,trunc_eq]
    exact hp _ hr
  have he := Moments.elem_of_power h
  have hh : Van f (elem y m-elem z m) := by
    rw [← trunc_eq]
    simpa only [elem,esymm_map_val,map_sum,map_prod] using he
  rw [← coeff_zero_eq_eval_zero,coeff_sub,Moments.rootsPoly_coeff _ (Nat.zero_le _),
    Moments.rootsPoly_coeff _ (Nat.zero_le _),Nat.sub_zero,← mul_sub]
  exact hh.left _

theorem projective (h : Bounds x d f n) : Projective x d (-d) f n := by
  have hh (a b w w' : T) : Van (f+n)
      ((gap x d (-d) a b).eval w-(gap x d (-d) a b).eval w') := by
    apply zero_power
    intro k hk
    have hp := projected h a b hk.le
    rwa [ite_eq_left hk] at hp
  refine ⟨?_,hh⟩
  intro a b w
  have hp : Van f ((gap x d (-d) a b).eval 0) := by
    apply power_zero_cost
    intro r hr
    exact (projected h a b hr).down (by split <;> omega)
  simpa only [sub_add_cancel] using ((hh a b w 0).down (Nat.le_add_right f n)).add hp

theorem front_value (x d : Fin m → T) (f : ℕ) :
    lead x d (-d) f = 2*(moments x d (m-1)).coeff f := by
  have he : moments x (delta d (-d)) (m-1)=2*moments x d (m-1) := by
    rw [moments,moments,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [delta,Pi.neg_apply];ring
  rw [lead,Many.edge,he,two_mul,coeff_add,two_mul]

end StanleyM3.Conic
