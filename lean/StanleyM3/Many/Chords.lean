module
public import StanleyM3.Moments.PolygonSize

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

/-- The residues of the two crossed directions, after subtracting
the common mean slope. The secant identities include coincident abscissae. -/
structure Chords (x y : Fin m → ℚ) (s : Fin m → Fin m → ℚ) (A B : ℚ) : Prop where
  size : 4 ≤ m
  live : ∃ i, y i ≠ 0
  shift : ∀ {i j}, i ≠ j → ∀ l, ∃ t, l ≠ t ∧ s l t = s i j
  neg : ∀ {i j}, i ≠ j → s j i = -s i j
  chord : ∀ {i j}, i ≠ j → s i j * (x i-x j) = y i+y j
  dual : ∀ {i j}, i ≠ j → s i j * (y i-y j) = A*(x i+x j)+B

variable {x y : Fin m → ℚ} {s : Fin m → Fin m → ℚ} {A B : ℚ}

theorem translation_zero {ι : Type} [Fintype ι] (D : ι → ℚ) (i : ι) (c : ℚ)
    (hs : ∀ t, ∃ u, D t-D u=c) : c=0 := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ D ⟨i,mem_univ _⟩
  obtain ⟨b,_,hb⟩ := exists_min_image univ D ⟨i,mem_univ _⟩
  obtain ⟨u,hu⟩ := hs a
  obtain ⟨v,hv⟩ := hs b
  linarith [ha u (mem_univ _),hb v (mem_univ _)]

variable (p : Chords x y s A B)
include p

theorem Chords.active : ∃ i j, i ≠ j ∧ s i j ≠ 0 := by
  obtain ⟨i,hi⟩ := p.live
  by_contra! h
  have hn (a b : Fin m) (hab : a ≠ b) : y a+y b=0 := by rw [← p.chord hab,h a b hab,zero_mul]
  have hh := p.size
  have hs := Fintype.card_fin m
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (univ.erase i).card by
    rw [card_erase_of_mem (mem_univ _),card_univ,hs];omega)
  apply hi
  linarith [hn a i (mem_erase.mp ha).1,hn b i (mem_erase.mp hb).1,hn a b hab]

theorem Chords.nondegenerate : A ≠ 0 := by
  rintro rfl
  obtain ⟨i,j,hij,hs⟩ := p.active
  have h := translation_zero (fun l => s i j*y l) i B fun l => by
    obtain ⟨t,ht,he⟩ := p.shift hij l
    exact ⟨t,by rw [← mul_sub,← he,p.dual ht,zero_mul,zero_add]⟩
  subst B
  have hh : ∀ l, ∃ t, y t=y l ∧ s i j*x l-s i j*x t=2*y l := by
    intro l
    obtain ⟨t,ht,he⟩ := p.shift hij l
    have hd := p.dual ht
    rw [he,zero_mul,add_zero] at hd
    have hy := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hs)
    exact ⟨t,hy.symm,by rw [← mul_sub,← he,p.chord ht,hy,two_mul]⟩
  obtain ⟨l,hl⟩ := p.live
  have hr := translation_zero (fun t : {t // y t=y l} => s i j*x t) ⟨l,rfl⟩ (2*y l)
    (fun t => by
      obtain ⟨u,hu,h⟩ := hh t
      exact ⟨⟨u,hu.trans t.property⟩,h.trans (by rw [t.property])⟩)
  exact hl (by linarith)

theorem Chords.den (h : i ≠ j) : (s i j)^2 ≠ A := by
  intro he
  have hs (i j : Fin m) (h : i ≠ j) (he : (s i j)^2 = A) (l : Fin m) :
      2*s i j*y l=2*A*x l+B := by
    obtain ⟨t,ht,hv⟩ := p.shift h l
    have hc := p.chord ht
    have hd := p.dual ht
    rw [hv] at hc hd
    linear_combination hd - s i j*hc + (x l-x t)*he
  obtain ⟨l,hl⟩ := p.live
  have h₁ := hs i j h he l
  have h₂ := hs j i h.symm (by rw [p.neg h,neg_sq,he]) l
  rw [p.neg h] at h₂
  have hz' : 2*s i j*y l=0 := by linarith
  exact p.nondegenerate (by
    rw [← he,(mul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hl)).resolve_left (by norm_num)]
    ring)

end StanleyM3.Many
