module
public import StanleyM3.Many.RowOrder

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

theorem den_sub {x D : Fin m → T} (h : i≠j) :
    den x D i-den x D j=(x i-x j)*eraseSum x D (omitTwo i j) 0 := by
  have h₁ : insert j (omitTwo i j)=univ.erase i := by
    exact insert_erase (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
  have h₂ : insert i (omitTwo i j)=univ.erase j := by
    rw [omitTwo,erase_right_comm]; exact insert_erase (mem_erase.mpr ⟨h,mem_univ _⟩)
  rw [← erase_den,← erase_den,← h₁,← h₂,
    erase_step x D _ (by simp [omitTwo]),erase_step x D _ (by simp [omitTwo])]
  ring

theorem Tests.close_den {x D : Fin m → T} (p : Tests x D f 1 1) (h : i≠j)
    (he : Van n (x i-x j)) : Van (n+(f+1)) (den x D i-den x D j) := by
  rw [den_sub h]
  exact he.mul (p.erase_low (by have := card_omit h;omega))

theorem exchange_den (x D V : Fin m → T) (i : Fin m) :
    den x D i * V i = den x V i * D i := by
  rw [den,den]
  ring


theorem exchange_add (x D V : Fin m → T) (i j : Fin m) :
    den x D i * (V i+V j) = den x V i * (D i+D j) +
      (den x D i-den x D j)*V j - (den x V i-den x V j)*D j := by
  rw [mul_add,exchange_den x D V i,mul_add,sub_mul,exchange_den x D V j]
  ring

variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {w W : ℕ}
variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem Network.transfer (i : Fin m) :
    Van (W+(k+e)) (den E (delta A A') i * (B i-B' i)) := by
  change Van _ (den E (delta A A') i * delta B B' i)
  rw [exchange_den]
  exact (q.regularV.node (by decide) i).low.mul (q.start i)

theorem Network.ratio {t : ℚ} (ht : t ≠ 0) (hn : Term n (B i-B' i) t) :
    W+(k+e) ≤ w+n :=
  ((q.regularD.node (by decide) i).mul hn).le (mul_ne_zero q.headD ht) (q.transfer i)

theorem Network.minimum (hi : (A i-A' i).coeff (k+e) ≠ 0) :
    ∃ n t, n ≤ e ∧ Term n (B i-B' i) t ∧ t ≠ 0 ∧ w+n=W+(k+e) := by
  obtain ⟨j,s,v,_,hs,hj,hv⟩ := q.get_term
  have hh := q.ratio hv hj
  have h₁ := (q.regularV.node (by decide) i).mul (q.start i).term
  have h₂ : ∀ n, Van n (B i-B' i) → w+n ≤ W+(k+e) := by
    intro l h
    apply h₁.le (mul_ne_zero q.headV hi)
    change Van _ (den E (delta B B') i * delta A A' i)
    rw [exchange_den]
    exact (q.regularD.node (by decide) i).low.mul h
  have hn : B i-B' i ≠ 0 := by
    intro h
    have hj' := h₂ (s+1) (by rw [h];exact Van.zero _)
    omega
  obtain ⟨n,t,ht,hne⟩ := first_term hn
  have hv' := (h₂ n ht.low).antisymm (q.ratio hne ht)
  exact ⟨n,t,by omega,ht,hne,hv'⟩


theorem Network.reflect_pair (h : i ≠ j)
    (hi : (A i-A' i).coeff (k+e)≠0)
    (hd : Van (ρ i j+(k+e)+1) ((A i-A' i)+(A j-A' j))) : False := by
  obtain ⟨n,t,hn,ht,ht',hr⟩ := q.minimum hi
  have he : Van (ρ i j) (E i-E j) := (q.e_order i j h).1
  have hj : Van n (B j-B' j) :=
    (q.regularD.node (by decide) j).cancel q.headD (by rw [hr]; exact q.transfer j)
  apply q.rejoin h hn ht' ht
  apply (q.regularD.node (by decide) i).cancel q.headD
  change Van _ (den E (delta A A') i * (delta B B' i+delta B B' j))
  rw [exchange_add]
  exact ((((q.regularV.node (by decide) i).low.mul hd).down (by omega)).add
    (((q.regularD.close_den h he).mul hj).down (by omega))).sub
    (((q.regularV.close_den h he).mul (q.start j)).down (by omega))

end StanleyM3.Many
