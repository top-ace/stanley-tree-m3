module
public import StanleyM3.GeoRows.RigidTests

/-! Leading polynomials in Lemma net, with the order variable X in
the coefficient ring and the node variable in the outer polynomial. -/
@[expose] public section
noncomputable section
namespace StanleyM3.SixDetails
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n j : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L V D : Fin m → T} {b i : Fin m}


def omitted (L : Fin m → T) (i : Fin m) : T[X] := ∏ j ∈ univ.erase i,(X+C (L j))

def nodalSum (L D : Fin m → T) : T[X] := ∑ i,C (D i)*omitted L i

def Normal (L D : Fin m → T) (w : ℕ) : Prop :=
  ∃ (δ : ℚ) (H : T[X]), δ≠0 ∧
    nodalSum L D=C (X^w)*(C (C δ)+C X*H)

def column (L D : Fin m → T) (k r : ℕ) :=
  ∑ i,D i*L i^k*(omitted L i).coeff r

theorem omitted_top (L : Fin m → T) (i : Fin m) :
    (omitted L i).Monic ∧ (omitted L i).natDegree=m-1 := by
  unfold omitted
  refine ⟨monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _,?_⟩
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin]

theorem omitted_coeff (L : Fin m → T) (i : Fin m) (r : ℕ) :
    (omitted L i).coeff r =
      (∏ j,(X+C (L j))).coeff (r+1)-L i*(omitted L i).coeff (r+1) := by
  rw [← mul_prod_erase _ _ (mem_univ i),← show omitted L i=∏ j ∈ univ.erase i,(X+C (L j)) from rfl,
    add_mul,coeff_add,coeff_X_mul,coeff_C_mul,add_sub_cancel_right]

theorem column_step (L D : Fin m → T) (k r : ℕ) :
    column L D k r =
      moments L D k * (∏ j,(X+C (L j))).coeff (r+1) - column L D (k+1) (r+1) := by
  rw [column,moments,column,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [omitted_coeff,pow_succ];ring

theorem column_term (hm : 0<m) (ht : Tests L D n 1 1) (hk : k+j=m-1) (hr : k≤r) :
    Term n (column L D k r) (if r=k then (-1:ℚ)^j*edge L D n 1 else 0) := by
  induction j generalizing k r with
  | zero =>
    rw [Nat.add_zero] at hk
    subst k
    rcases hr.eq_or_lt with rfl|hr
    · have hc (i) : (omitted L i).coeff (m-1)=1 := by
        rw [← (omitted_top L i).2];exact (omitted_top L i).1.coeff_natDegree
      simp only [column,hc,mul_one,ite_true,pow_zero,one_mul]
      exact (ht.all _).term
    have hc (i) : (omitted L i).coeff r=0 :=
      coeff_eq_zero_of_natDegree_lt ((omitted_top L i).2.trans_lt hr)
    simp only [column,hc,mul_zero,sum_const_zero,ite_eq_right hr.ne']
    exact ⟨Van.zero _,coeff_zero _⟩
  | succ j ih =>
    have hl := (ht.low k (by omega)).right ((∏ i,(X+C (L i))).coeff (r+1))
    have hv : Term n _ 0 := ⟨hl.down (Nat.le_succ _),hl.at_zero (Nat.lt_succ_self _)⟩
    rw [column_step]
    convert hv.sub (ih (k:=k+1) (r:=r+1) (by omega) (by omega)) using 1
    simp only [Nat.add_left_inj,pow_succ]
    split <;> ring

theorem normalize (hm : 0<m) (ht : Tests L D n 1 1) (he : edge L D n 1≠0) :
    Normal L D n := by
  let δ := (-1:ℚ)^(m-1)*edge L D n 1
  have hn : δ≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) he
  have hd : C ((X:T)^(n+1)) ∣ nodalSum L D-C (X^n*C δ) := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro r
    have hh := column_term (j:=m-1) (k:=0) (r:=r) hm ht (by omega) (by omega)
    have hc : (nodalSum L D).coeff r=column L D 0 r := by
      simp only [nodalSum,finsetSum_coeff,coeff_C_mul,column,pow_zero,mul_one]
    rw [coeff_sub,hc,coeff_C]
    by_cases hr : r=0
    · rw [ite_eq_left hr] at hh ⊢
      have h₀ := (Term.zero (C δ)).scale n
      rw [Nat.add_zero,coeff_C_zero] at h₀
      have hf := hh.sub h₀
      exact (hf.low.step (hf.coeff.trans (sub_self _))).dvd
    rw [ite_eq_right hr] at hh ⊢
    rw [sub_zero]
    exact (hh.low.step hh.coeff).dvd
  obtain ⟨H,hH⟩ := hd
  refine ⟨δ,H,hn,?_⟩
  rw [sub_eq_iff_eq_add] at hH
  rw [hH,pow_succ,map_mul,map_mul]
  ring

end StanleyM3.SixDetails
