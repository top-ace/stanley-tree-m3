module
public import StanleyM3.Three.LastEdge

/-! The coefficient change at position i is the indicator of an
actual position minus the same indicator n positions earlier. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
open Finset
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

namespace Source
variable (s₀ : Source p x y j d n f)
include s₀

theorem one_piece (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : b ≤ p.b)
    (hi : i ∈ Ico 1 b) :
    Close n (pieceAt x b i) (pieceAt y b i) ∧
    (pieceAt x b i).coeff n - (pieceAt y b i).coeff n =
      if b-i = n then -event x j f i else 0 := by
  obtain ⟨hp,hl⟩ := mem_Ico.mp hi
  have ha := p.half
  have hx' : b < x.order := by rw [q.maximal _ hx];omega
  have hy' : b < y.order := by rw [q.maximal _ hy];omega
  by_cases hh : n < b-i
  · have he := Close.of_dvd (pieceAt_cost x hl.le hx') (pieceAt_cost y hl.le hy')
    exact ⟨he.mono hh.le,by rw [ite_eq_right hh.ne',he.coeff hh,sub_self]⟩
  rw [pieceAt_eq x hl.le hx',pieceAt_eq y hl.le hy',← same_presence hx hy (hl.le.trans hb)]
  by_cases hv : Present x i
  · rw [ite_eq_left hv,ite_eq_left hv]
    rcases (not_lt.mp hh).eq_or_lt with e|e
    · rw [e,ite_eq_left rfl]
      refine ⟨Close.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left ..) _)
        (dvd_mul_of_dvd_right (dvd_mul_left ..) _),?_⟩
      rw [← mul_assoc,← mul_assoc,coeff_mul_X_pow',coeff_mul_X_pow',ite_eq_left le_rfl,
        ite_eq_left le_rfl,Nat.sub_self,coeff_mul_C,coeff_mul_C,geom_zero (bounds _).2,
        geom_zero (bounds _).2,one_mul,one_mul,s₀.lower_lead hx hy (by omega) hv]
    have hu := common_upper hx hy (by omega) hv hp
      (fun t ht => s₀.similar t (by omega)) q
    have hd : Close n (pathProd x i) (pathProd y i) := (s₀.similar _ (by omega)).product
    have he := (lower_close q hx hy (by omega) hv s₀.n_lt.le hd).coeff e
    rw [leafAt,leafAt,he]
    have ht := hu.times (dvd_mul_left (X^(b-i)) (C ((geom (Path.lower y i).P).coeff (b-i))))
    exact ⟨ht.mono (by omega),by rw [ite_eq_right e.ne,ht.coeff (by omega : n<n+(b-i)),sub_self]⟩
  rw [ite_eq_right hv,ite_eq_right hv,sub_self,event,ite_eq_right (fun h : j ≤ i ∧ Present x i => hv h.2),neg_zero,
    ite_self]
  exact ⟨Close.refl _ _,rfl⟩

theorem lower_terms (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : b ≤ p.b) :
    Close n (termAt x b) (termAt y b) ∧
    (termAt x b).coeff n - (termAt y b).coeff n = -event x j f (b-n) := by
  rw [termAt_eq,termAt_eq]
  refine ⟨Close.sum _ (fun _ hi => (s₀.one_piece hx hy hb hi).1),?_⟩
  rw [finsetSum_coeff,finsetSum_coeff,← sum_sub_distrib,
    sum_congr rfl (fun i hi => (s₀.one_piece hx hy hb hi).2)]
  have hp := s₀.positive
  by_cases hh : n < b
  · rw [sum_eq_single_of_mem (b-n) (mem_Ico.mpr (by omega)),Nat.sub_sub_self hh.le,
      ite_eq_left rfl]
    intro i hi hne
    have := mem_Ico.mp hi
    exact ite_eq_right (by omega)
  rw [event_below (by have := s₀.j_pos;omega : b-n<j),neg_zero]
  apply sum_eq_zero
  intro i hi
  have := mem_Ico.mp hi
  exact ite_eq_right (by omega)

theorem delta (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : b ≤ p.b) :
    Close n (markAt x b) (markAt y b) ∧
    (markAt x b).coeff n - (markAt y b).coeff n = swing x j n f b := by
  have h₀ := s₀.j_pos
  rcases b.eq_zero_or_pos with rfl|hp
  · rw [markAt_zero,markAt_zero,swing,Nat.zero_sub,sub_self,sub_self]
    exact ⟨Close.refl _ _,rfl⟩
  obtain ⟨he,he'⟩ := s₀.lower_terms hx hy hb
  have ha := p.half
  have ht : Close (n+1) (C (leafAt x b)*X^b) (C (leafAt y b)*X^b) := by
    by_cases hl : b ≤ n
    · have hc : leafAt x b = leafAt y b := by
        rw [leafAt,leafAt,geom_coeff,geom_coeff]
        exact congrArg HFT.High.barR (q.common _ (hl.trans_lt s₀.n_lt) _ hx _ hy)
      rw [hc];exact Close.refl _ _
    exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  rw [markAt_eq _ hp (by rw [q.maximal _ hx];omega),
    markAt_eq _ hp (by rw [q.maximal _ hy];omega),← same_presence hx hy hb]
  by_cases hv : Present x b
  · rw [ite_eq_left hv,ite_eq_left hv]
    refine ⟨(he.add (ht.mono (by omega))).add
      (common_upper hx hy (by omega) hv hp (fun t hh => s₀.similar t (by omega)) q),?_⟩
    rw [coeff_add,coeff_add,coeff_add,coeff_add,ht.coeff (by omega : n<n+1),swing]
    linear_combination he' + s₀.upper_lead hx hy hb hp hv
  rw [ite_eq_right hv,ite_eq_right hv,add_zero,add_zero]
  refine ⟨he.add (ht.mono (by omega)),?_⟩
  rw [coeff_add,coeff_add,ht.coeff (by omega : n<n+1),add_sub_add_right_eq_sub,swing,
    event,ite_eq_right (fun h => hv h.2),zero_sub,he']

end Source
end StanleyM3.Three

