module
public import StanleyM3.GeoRows.RigidTests
public import StanleyM3.GeoRows.Restore

/-! A nonzero last moment excludes a triangular recurrence starting
at zero.  Uniform contacts also recover the order of each weight
from its nodal product. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem triangle (hm : 0<m) (ht : Tests L V W 1 1) (he : edge L V W 1≠0)
    (hf : F.coeff 0≠0) (hh : H.coeff 0≠0) (hj : ∑ i,J i=0)
    (h : ∀ r<m, Van (W+1) (F*moments L V r-U*moments L J r-H*moments L J (r+1))) :
    False := by
  have low (r : ℕ) (hr : r<m) : Van (W+1) (moments L J r) := by
    induction r with
    | zero => simp only [moments,pow_zero,mul_one,hj];exact .zero _
    | succ r ih =>
      have hl := (((ht.low _ hr).left F).sub ((ih (by omega)).left U)).sub (h r (by omega))
      rw [sub_sub_cancel] at hl
      exact hl.cancel_unit hh
  have hl := (h (m-1) (by omega)).add ((extend_low hm low (m-1+1)).left H)
  rw [sub_add_cancel] at hl
  have ht' := hl.add ((low (m-1) (by omega)).left U)
  rw [sub_add_cancel] at ht'
  exact he ((ht'.cancel_unit hf).at_zero (Nat.lt_succ_self _))

theorem individual (ht : Tests L V W 1 1) (hx : ∀ i,L i=X^u*x i)
    (hi : Function.Injective (value x)) (hs : s+(m-1)*u ≤ W) (i : Fin m) :
    Van s (V i) := by
  have hf (j) : Term u (L i-L j) (value x i-value x j) := by
    have he := (Term.zero (x i-x j)).scale u
    rw [add_zero,coeff_sub] at he
    rw [hx,hx,← mul_sub];exact he
  have hp := Term.prod (S:=univ.erase i) (k:=fun _ => u) (f:=fun j => L i-L j)
    (b:=fun j => value x i-value x j) (fun j _ => hf j)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at hp
  apply hp.cancel (prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
    (hi.ne (mem_erase.mp hj).1.symm))
  rw [add_comm,mul_comm _ (V i)]
  exact (ht.node (by decide) i).low.down hs

def offset (E : Fin m → T) (b : Fin m) (i : Fin m) := E i-E b
def charge (A A' : Fin m → T) (k e : ℕ) (i : Fin m) := (A i-A' i).coeff (k+e)

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem floorE (b i : Fin m) : Van u (offset E b i) := by
  by_cases hi : i=b
  · rw [offset,hi,sub_self];exact Van.zero _
  exact (show Van (ρ i b) (E i-E b) from (q.e_order i b hi).1).down (q.between i b hi).1

theorem floorZ (b i : Fin m) : Van e (Z i-Z b) := by
  by_cases hi : i=b
  · rw [hi,sub_self];exact Van.zero _
  exact (show Van (ρ i b) (Z i-Z b) from (q.z_order i b hi).1).down
    (q.low.trans (q.between i b hi).1)

theorem total_bound : (m-1)*u ≤ W := by
  obtain ⟨i,_,_⟩ := q.achieved
  simpa only [zero_add] using size_lower (floorE q i) (fun _ => Van.bottom _)
    (shifted_edge q.regularV q.headV i)

theorem size_weak : e ≤ W := by
  have hb := Nat.mul_le_mul_right u (by have := q.size;omega : 1≤m-1)
  rw [one_mul] at hb
  exact q.low.trans (hb.trans (total_bound q))

theorem initial_sum : ∑ i,J i=0 := by
  obtain ⟨b,_,_⟩ := q.achieved
  have hz : Van e (∑ i,delta B B' i) := by
    simpa only [moments,pow_zero,mul_one] using (q.regularV.all 0).down (size_weak q)
  have hh : Van e ((∑ i,delta B B' i)-Z b*∑ i,J i) := by
    rw [mul_sum]
    apply Van.equal
    intro i _
    have hv := ((floorZ q b i).right (J i)).add
      (((Van.bottom (C (charge A A' k e i))).scale (k+e)).down (by omega : e≤k+e+0))
    rw [delta,q.newmark,← sub_add_eq_add_sub,← sub_mul]
    exact hv
  have hv := hz.sub hh
  rw [sub_sub_cancel] at hv
  apply (hv.cancel_unit (q.z_unit b)).kill
  exact (natDegree_sum_le_of_forall_le _ _ (fun i _ => Nat.le_sub_one_of_lt (q.proper i))).trans_lt
    (by have := q.pos;omega)

theorem cost_upper (b : Fin m) (hx : ∀ i,offset E b i=X^u*x i)
    (hi : Function.Injective (value x)) : W<e+(m-1)*u := by
  by_contra! h
  obtain ⟨i,hi'⟩ := q.wrong
  have hv := individual (shifted_test q.regularV b) hx hi h i
  rw [delta,q.newmark] at hv
  have ht := hv.sub (((Van.bottom (C ((A i-A' i).coeff (k+e)))).scale (k+e)).down
    (by omega : e≤k+e+0))
  rw [add_sub_cancel_right] at ht
  exact hi' ((ht.cancel_unit (q.z_unit i)).kill (q.proper i))

end StanleyM3.GeoRows.Rigidity
