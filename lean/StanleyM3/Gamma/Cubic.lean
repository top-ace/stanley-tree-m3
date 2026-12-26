module
public import StanleyM3.Gamma.Twisted

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {t : Fin m → Fr} {U V : Fin m → R}

theorem twist_prod
    (h : ∀ i j, i+j=n → Twisted t d (fun v => entries U i v*entries V j v)) :
    Twisted t d (entries (fun v => U v*V v) n) := by
  unfold entries
  simp only [entry_mul]
  apply Twisted.sum
  rintro ⟨i,j⟩ hij
  exact h i j (mem_antidiagonal.mp hij)

theorem span_prod
    (h : ∀ i j, i+j=n → Span t d (fun v => entries U i v*entries V j v)) :
    Span t d (entries (fun v => U v*V v) n) := by
  unfold entries
  simp only [entry_mul]
  apply Span.sum
  rintro ⟨i,j⟩ hij
  exact h i j (mem_antidiagonal.mp hij)

theorem vanish_power (h : Agree i F 0) (r : ℕ) : Agree (r*i) (F^r) 0 := by
  induction r with
  | zero => simp only [zero_mul];intro _ he;omega
  | succ r ih => rw [Nat.succ_mul,pow_succ];exact ih.vanish_mul h

theorem mean_square (h₀ : ∀ v, Agree (k+1) (U v) 0)
    (hv : ∀ i ≤ 2*k, Span t 1 (entries U i)) (hn : n ≤ 3*k) :
    Span t 2 (entries (fun v => U v ^ 2) n) := by
  simp only [pow_two]
  apply coeff_span_mul (d:=1) (e:=1)
  · intro i j he
    by_cases h : i ≤ 2*k
    · exact .inl (hv i h)
    exact .inr (fun v => entry_zero (h₀ v) (by omega))
  intro i j he
  by_cases h : j ≤ 2*k
  · exact .inl (hv j h)
  exact .inr (fun v => entry_zero (h₀ v) (by omega))

theorem cubic_linear (h₀ : ∀ v, Agree (k+1) (U v) 0)
    (hv : ∀ i ≤ 2*k, Span t 1 (entries U i)) (h₁ : ∀ v, Agree q (V v) 0)
    (hd : ∀ i < q+k, Twisted t 0 (entries V i)) (hq : 2*q ≤ 3*k) :
    Twisted t 2 (entries (fun v => V v * U v ^ 2) (3*q)) := by
  apply twist_prod
  intro i j he
  by_cases hl : i < q
  · simp only [entries,entry_zero (h₁ _) hl,zero_mul]
    exact Twisted.zero ..
  by_cases hu : j < 2*(k+1)
  · have hz (v) := entry_zero (vanish_power (h₀ v) 2) hu
    simp only [entries,hz,mul_zero];exact Twisted.zero ..
  exact (hd i (by omega)).mul (mean_square h₀ hv (by omega))

theorem cube_leading (h : Agree q F 0) : entry (3*q) (F^3) = (entry q F)^3 := by
  have he : WeightAt F q (layer F q) := ⟨h,rfl⟩
  rw [entry,show 3*q=q+q+q by omega,show F^3=F*F*F by ring,
    ((he.mul he).mul he).value,map_mul,map_mul,entry]
  ring

theorem entry_add (n : ℕ) (A B : R) : entry n (A+B) = entry n A+entry n B := by
  simp only [entry,Connected.layer_add,map_add]

theorem entry_sub (n : ℕ) (A B : R) : entry n (A-B) = entry n A-entry n B := by
  simp only [entry,Path.layer_sub,map_sub]

theorem entry_nat (n d : ℕ) (B : R) : entry n (d*B) = d * entry n B := by
  rw [entry,layer_zero_mul (by simp [Pure]),map_mul,map_natCast,entry]

theorem cubic_entry (h : Agree q (F-G) 0) :
    4*entry (3*q) (F^3-G^3) =
      3 * entry (3*q) ((F-G)*(F+G)^2) + entry q (F-G)^3 := by
  have hh : (↑(4:ℕ):R)*(F^3-G^3) = (↑(3:ℕ):R)*((F-G)*(F+G)^2)+(F-G)^3 := by norm_num;ring
  have ht := congrArg (entry (3*q)) hh
  rw [entry_nat,entry_add,entry_nat,cube_leading h] at ht
  norm_num at ht
  exact ht

end StanleyM3.Gamma
