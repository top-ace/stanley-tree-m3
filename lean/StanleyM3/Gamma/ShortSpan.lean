module
public import StanleyM3.Gamma.NoMismatch

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {t U V : Fin m → Fr}

theorem bridge_span (ht : Function.Injective t)
    (h : ∀ i, i+1+1 < m → ∑ j, t j^i * U j=0)
    {c : Fr} (hc : c ≠ 0) (hc' : ∀ i, U i = alpha t i*c*V i) : Span t 1 V := by
  apply Moments.poly_of_low_moments ht
  intro i hi
  apply mul_left_cancel₀ hc
  rw [mul_zero,mul_sum]
  exact Eq.trans (sum_congr rfl fun j _ => by rw [hc' j];ring) (h i hi)

theorem mixed_test {f h₀ b : RTree → R}
    (hp : ∀ z v : ℚ, Agree n (bracket l h
      (fun t => ((b t + scalar z*f t)+scalar v*h₀ t)^(1+i+1))) 0) :
    Agree n (bracket l h (fun z => f z^i * (h₀ z * b z))) 0 := by
  have hm (z : ℚ) :=
    mixed_power (r:=1+i) (i:=1) (f:=h₀) (b:=fun t => b t+scalar z*f t) (hp z)
  simp only [pow_one] at hm
  have he := polar_power (n:=n) (f:=f) (b:=b) (h₀:=h₀) (l:=l) (h:=h) (r:=1) (i:=i)
    (fun z => by simpa only [mul_comm] using hm z)
  simpa only [pow_one,mul_comm,mul_assoc,mul_left_comm] using he

theorem compare_rows {F : RTree → R} (p : Matching g x y)
    (hm : Agree w (bracket l h (fun z => label k z^i*F z)) 0)
    (hi : n+k*i<w) :
    ∑ v, pts k x v^i * entry n (F (y v)-F (x v)) = 0 := by
  have hh := layers_agree hm hi
  rw [bracket,Path.layer_sub,strip,strip,list_sum p.left,list_sum p.right] at hh
  have he (z) : layer (label k z^i * F z) (n+k*i) = label k z^i * layer (F z) n := by
    rw [mul_comm,Path.layer_product_pure _ (pure_pow (show Pure k (label k z) from layer_pure ..) i),
      ite_eq_left (by omega),Nat.add_sub_cancel,mul_comm]
  simp only [he] at hh
  simp only [p.same] at hh
  have ht := congrArg emb (sub_eq_zero.mp hh).symm
  simp only [pts,entry,Path.layer_sub,map_sub,mul_sub,sum_sub_distrib,sub_eq_zero]
  simpa only [map_sum,map_mul,map_pow] using ht

variable {B' : Fin m → R}

theorem Frame.short_solve (p : Frame g x y q w) (hn : n < k)
    (hV : ∀ b ≤ n, ∀ i, i+1+1 < m →
      ∑ v, pts k x v^i * entry (q+b) (B' v*gapVec k x y v)=0) :
    Span (pts k x) 1 (entries B' n) := by
  obtain ⟨c,hc,ha⟩ := p.principal
  suffices ∀ b ≤ n, Span (pts k x) 1 (entries B' b) from this n le_rfl
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb
    apply bridge_span p.distinct (U:=fun j => entries B' b j * deltaRow k x y q j) _ hc
    · intro j
      dsimp only [deltaRow]
      rw [ha,mul_comm]
    intro i hi
    have h₀ := hV b hb i hi
    simp only [entry_mul,Finset.mul_sum] at h₀
    rw [sum_comm,sum_eq_single_of_mem (b,q) (by simp [add_comm])] at h₀
    · simp only [entries,delta_entry]
      exact h₀
    rintro ⟨r,s⟩ hrs he
    simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at hrs he
    by_cases hs : s < q
    · exact sum_eq_zero fun j _ => by
        rw [show entry s (gapVec k x y j) = 0 from entry_zero (p.first_difference j).1 hs,
          mul_zero,mul_zero]
    have hh := ((ih r (by omega) (by omega)).twist (p.diff_span (i:=s) (by omega))).cancel
      p.distinct (r:=i) (by omega)
    exact hh

end StanleyM3.Gamma
