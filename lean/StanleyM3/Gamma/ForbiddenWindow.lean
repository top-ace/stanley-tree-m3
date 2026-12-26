module
public import StanleyM3.Gamma.Extend

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open HFT.IntegralTree (embed injective)
variable {D : Op} {c' : ℕ → ℕ}

theorem pull_start (hB : Starts b B) (h : Agree (i+b) (B*F) 0) : Agree i F 0 := by
  by_cases he : F=0
  · rw [he];exact Agree.refl _ _
  have hs := starts he
  have hl := hB.mul hs
  have hv := h.le_first hl.ne
  rw [hl.first_eq] at hv
  exact hs.1.mono (by omega)

theorem precise_low (g : Data a m s k l h u) (hd : Direction a L c' D) (hl : L < a)
    (hc : Loss (a-2*k) D) (hB : Starts k B)
    (hf : ∀ z ∈ l+h, D z.Q = B*(label k z-label k g.base))
    {K : Type} [Field K] (φ : HFT.IntegralTree.Z →+* K)
    (hi : i+j*a ≤ (m-1)*a+s) :
    (g.leading φ i j).coeff 0 = 0 := by
  have hu : j*(a-2*k)+(i+k*j+1+k*j+a*0) ≤ (m-1)*a+s+1 := by
    have hh := Nat.mul_le_mul_left j g.short.le
    rw [Nat.mul_sub,mul_zero]
    rw [mul_left_comm j 2,mul_comm j k] at hh ⊢
    omega
  have hx := board_low g.toGamma hd hl hc hf hu
  let F := fun z => label k z-label k g.base
  change Agree (i+k*j+1+k*j) (cell Q (fun z => B*F z) l h j 0) 0 at hx
  rw [cell_scale (f':=F) (G:=B) Q (fun z _ => rfl)] at hx
  have he := pull_start (hB.pow j) hx
  have hh : X^(i+k*j+1) ∣ wt (cell Q (fun z => (1:R)*F z) l h j 0) := by
    simp only [one_mul]
    exact X_pow_dvd_iff.mpr fun _ hu => layers_agree he hu
  unfold F at hh
  rw [g.scale,map_one,one_mul,add_right_comm,pow_add,mul_right_comm] at hh
  have he' := (mul_dvd_mul_iff_right (pow_ne_zero (k*j) (X_ne_zero (R:=R)))).mp hh
  rw [mul_comm] at he'
  have hn : ((C (embed g.G))^j).coeff 0 ≠ 0 := by
    rw [← map_pow,coeff_C_zero]
    exact pow_ne_zero j ((map_ne_zero_iff _ injective).mpr g.nonzero)
  apply grid_zero φ
  rw [grid_entry]
  exact X_pow_dvd_iff.mp (cancel_mod hn he') i (by omega)

theorem forbidden (g : Data a m s k l h u) (hd : Direction a L c' D) (hl : L < a)
    (hc : Loss (a-2*k) D) (hB : Starts k B)
    (hf : ∀ z ∈ l+h, D z.Q = B*(label k z-label k g.base)) : False := by
  obtain ⟨K,hK,h₀,φ,z,p⟩ := g.collision
  obtain ⟨n,j,hj⟩ := p.initial_layer
  obtain ⟨c,hn,he⟩ := hj.shape
  have hu := hj.single_upper hj.start_segment
  have hh : n+j*a ≤ (m-1)*a+s := by
    rw [show m-1=j+1 by have := hj.one_pair.1;omega,Nat.succ_mul]
    omega
  have hz := precise_low g hd hl hc hB hf φ hh
  rw [he,coeff_mul_C,coeff_add,coeff_X_zero,add_zero,coeff_one,ite_eq_left rfl,one_mul] at hz
  exact hn hz

end StanleyM3.Gamma
