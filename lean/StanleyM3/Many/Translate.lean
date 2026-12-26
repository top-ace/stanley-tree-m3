module
public import StanleyM3.Many.RawCoeff

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

abbrev TaylorRing (n : ℕ) := T ⧸ (Ideal.span ({(X:T)^n} : Set T))
abbrev trunc (n : ℕ) : T →+* TaylorRing n := Ideal.Quotient.mk _

theorem trunc_eq {p q : T} : trunc n p=trunc n q ↔ Van n (p-q) := by
  rw [trunc,Ideal.Quotient.eq,Ideal.mem_span_singleton,Van]

theorem pow_trunc (Y : Fin m → T) (n k : ℕ) :
    trunc n (power Y k)=power (fun i => trunc n (Y i)) k := by
  rw [power,map_sum,power];simp only [map_pow]

theorem zero_power {Y Y' : Fin m → T}
    (h : ∀ k<m, Van n (power Y k - power Y' k)) (r s : T) :
    Van n ((rootsPoly Y-rootsPoly Y').eval r - (rootsPoly Y-rootsPoly Y').eval s) := by
  by_cases hn : n=0
  · subst n;exact Van.bottom _
  have hne : (1:TaylorRing n) ≠ 0 := by
    rw [← map_one (trunc n),← map_zero (trunc n),Ne,trunc_eq,sub_zero]
    intro ht
    have hx := ht.at_zero (Nat.pos_of_ne_zero hn)
    simp at hx
  let : Nontrivial (TaylorRing n) := ⟨1,0,hne⟩
  have he (k) (hk : k<m) :
      power (fun i => trunc n (Y i)) k=power (fun i => trunc n (Y' i)) k := by
    rw [← pow_trunc,← pow_trunc,trunc_eq];exact h _ hk
  obtain ⟨a,ha⟩ := constant_of_powers he
  have hv (b : T) : trunc n ((rootsPoly Y-rootsPoly Y').eval b)=a := by
    have hh := congrArg (eval (trunc n b)) ha
    simp only [eval_sub,eval_rootsPoly,eval_C] at hh
    simpa only [eval_sub,eval_rootsPoly,map_sub,map_prod] using hh
  rw [← trunc_eq,hv,hv]

theorem translate_power {Y Y' : Fin m → T}
    (h : ∀ k<m,Van n (power Y k - power Y' k)) (a : T) (hk : k<m) :
    Van n (power (fun i => Y i-a) k-power (fun i => Y' i-a) k) := by
  have hv (b : T) :
      (rootsPoly (fun i => Y i-a)-rootsPoly (fun i => Y' i-a)).eval b =
      (rootsPoly Y-rootsPoly Y').eval (b+a) := by
    simp only [eval_sub,eval_rootsPoly]
    congr 1 <;> exact prod_congr rfl fun _ _ => by ring
  let G := rootsPoly (fun i => Y i-a)-rootsPoly (fun i => Y' i-a)
  have hh : ∀ b,Van n ((G-C (G.eval 0)).eval b) := fun b => by
    rw [eval_sub,eval_C]; unfold G; rw [hv,hv]; exact zero_power h _ _
  apply power_low
  intro j hj
  apply elem_low
  intro l hl
  have ht := sampled hh (m-l)
  rw [coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero] at ht
  exact ht

end StanleyM3.Many
