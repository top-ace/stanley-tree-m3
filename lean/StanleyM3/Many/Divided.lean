module
public import StanleyM3.Many.Eliminate

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x D y z : Fin m → T} {S : Finset (Fin m)}

def den (x D : Fin m → T) (i : Fin m) := D i * ∏ j ∈ univ.erase i,(x i-x j)

def omitTwo (i j : Fin m) := (univ.erase i).erase j

theorem erase_den (x D : Fin m → T) (i : Fin m) :
    eraseSum x D (univ.erase i) 0 = den x D i := by
  simp only [eraseSum,pow_zero,mul_one]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rfl
  intro b hb he
  rw [prod_eq_zero (mem_erase.mpr ⟨he,hb⟩) (sub_self (x b)),mul_zero]

theorem Tests.node (p : Tests x D f n 1) (hn : 0<n) (i : Fin m) :
    Term f (den x D i) (edge x D f 1) := by
  rw [← erase_den]
  exact ⟨p.erase_all _ _,p.erase_front hn (by
    have h := i.isLt
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega)⟩

theorem card_omit (h : i ≠ j) : (omitTwo i j).card+2=m := by
  have hm := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial (Fin m) from ⟨i,j,h⟩)
  rw [Fintype.card_fin] at hm
  rw [omitTwo,card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem sum_omit (f : Fin m → ℚ) (h : i ≠ j) :
    ∑ l ∈ omitTwo i j,f l = (∑ l,f l)-f i-f j := by
  rw [omitTwo,eq_sub_iff_add_eq,sum_erase_add _ f (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    eq_sub_iff_add_eq,sum_erase_add _ f (mem_univ _)]

theorem split_secant (x D L : Fin m → T) (h : i ≠ j) :
    (x i-x j) * (eraseSum x (fun l => D l*L l) (omitTwo i j) 0 -
      L j * eraseSum x D (omitTwo i j) 0) = (L i-L j)*den x D i := by
  simp only [eraseSum,pow_zero,mul_one,mul_sum,← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [den,← mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩ : j ∈ univ.erase i),omitTwo]
    ring
  intro l hl hli
  by_cases he : l=j
  · subst l; ring
  rw [omitTwo,prod_eq_zero (mem_erase.mpr ⟨he,mem_erase.mpr ⟨hli,hl⟩⟩) (sub_self (x l))]
  ring

theorem Tests.secant {L : Fin m → T} (p : Tests x D f n 1)
    (q : Tests x (fun l => D l*L l) f n r)
    (hn : 0<n) (h : i ≠ j) {t : ℚ}
    (hx : Term a (x i-x j) t) {b : ℚ} (hv : Term a (L i-L j) b) :
    t*(eraseSum x (fun l => D l*L l) (omitTwo i j) 0).coeff f = b*edge x D f 1 := by
  have he := p.erase_low (show 0+(omitTwo i j).card+1<m by have := card_omit h;omega)
  have hh := (hx.mul ((q.erase_all (omitTwo i j) 0).sub
    ((he.down (show f≤f+n by omega)).left (L j))).term).coeff
  rw [split_secant x D L h,(hv.mul (p.node hn i)).coeff,coeff_sub,
    (he.left (L j)).at_zero (show f<f+n by omega),sub_zero] at hh
  exact hh.symm

end StanleyM3.Many
