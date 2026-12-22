module
public import StanleyM3.HFT.Eliminant

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem gain {V S L T : Γ} {B r m n : ℕ} (ht : 1 < T)
    (h₁ : V*T = T^m*S) (h₂ : L*T = T^r*S) (hb : L ≤ T^B) (hg : B+m+n < r) :
    V*T^n < 1 := by
  have hp := zero_lt_one.trans ht
  have e : V*T^r = L*T^m := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_right_comm,h₁,mul_right_comm L,h₂]
    ac_rfl
  apply (mul_lt_mul_iff_left₀ (pow_pos hp r)).mp
  rw [one_mul,mul_right_comm,e]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb zero_le) zero_le).trans_lt
    (by rw [← pow_add,← pow_add]; exact pow_lt_pow_right₀ ht hg)

theorem near_parameter (hw : Place.Base K w) (_ht : 1 < w t) (hy : w (y-t) < w t)
    (ha : IsAlgebraic K a) (ha' : a ≠ 0) (hu : w (u-a*t^p) < w t^p) :
    w u = w t^p ∧ w (u-a*y^p) < w y^p := by
  have hv : w (a*t^p) = w t^p := by rw [map_mul,unit_alg hw ha ha',one_mul,map_pow]
  refine ⟨(near_value (hu.trans_eq hv.symm)).trans hv,?_⟩
  rw [near_value hy]
  apply near_chain hu
  rw [w.map_sub_swap]
  exact near_scale (unit_alg hw ha ha') (near_pow hy p)

theorem force_equal [CharZero K] [CharZero E] (hP : Reverse K t u P) (hQ : Reverse K y u Q)
    (hd : P.natDegree ≤ n) (hd' : Q.natDegree ≤ n) (hn : d ≤ n) (hn' : n ≤ d+1) (hdd : 1 < d)
    (hb : Box p (p*P.natDegree) P) (hr : Box p (p*Q.natDegree) Q)
    (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a) (ha' : a ≠ 0)
    (hu : w (u-a*t^p) < w t^p) (heq : (minpoly K a).natDegree = d)
    (hp : 0 < p) (hy : w (y-t) < w t)
    {L : Γ} {B : ℕ} (hL : L*w t = w t^r*w (y-t))
    (hB : L ≤ w t^B) (hg : B+p*n+slack p d n < r) : y = t := by
  by_contra hne
  have hy' := near_value hy
  obtain ⟨hv,hu'⟩ := near_parameter hw ht hy ha ha' hu
  have hs' : w (t-y) < w y := by rwa [w.map_sub_swap,hy']
  have hh := reverse_distance hQ hr hp hw (ht.trans_eq hy'.symm) hs' (Ne.symm hne) ha ha' hu' (by omega)
  rw [hy',w.map_sub_swap t y] at hh
  have he' : w (val₂ Q t u) * w t^(p*(n-Q.natDegree)+slack p d n) < 1 := by
    apply gain ht hh hL hB
    rw [← add_assoc,add_assoc B,← Nat.left_distrib,Nat.add_sub_of_le hd']
    exact hg
  have he := eliminate_near hP.monic hQ.monic hd hd' hn hn' hdd hb hr hw ht ha hu hv
    hP.vanish he' heq
  rw [he,map_zero,zero_mul] at hh
  exact (mul_pos (pow_pos (zero_lt_one.trans ht) _) (w.pos_iff.mpr (sub_ne_zero.mpr hne))).ne hh


theorem class_bound (hP : P ≠ 0) (hw : Place.Base K w) (ht : 1 < w t) (hy : 1 < w y)
    (ha : IsAlgebraic K a) (hb : IsAlgebraic K b)
    (hu : w (u-a*t^p) < w t^p) (hu' : w (u-b*y^p) < w y^p)
    (hd : (minpoly K a).natDegree = d) (hd' : (minpoly K b).natDegree = d)
    (hne : minpoly K a ≠ minpoly K b)
    (he : val₂ P t u = 0) (he' : val₂ P y u = 0) : 2*d ≤ P.natDegree := by
  obtain ⟨n,h,hne'⟩ := highest p hP
  have h₁ := minpoly.dvd K a (h.zero_top hw ht ha hu (by
    rw [he,map_zero]; exact pow_pos (zero_lt_one.trans ht) n))
  have h₂ := minpoly.dvd K b (h.zero_top hw hy hb hu' (by
    rw [he',map_zero]; exact pow_pos (zero_lt_one.trans hy) n))
  have hp : minpoly K a * minpoly K b ∣ roof p n P := by
    obtain ⟨F,hF⟩ := h₁
    rw [hF] at h₂ ⊢
    have h₃ := (minpoly.irreducible hb.isIntegral).prime.dvd_or_dvd h₂
    refine mul_dvd_mul_left _ (h₃.resolve_left fun h₀ => hne ?_)
    exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hb.isIntegral)
      (minpoly.monic ha.isIntegral) h₀ (hd.trans hd'.symm).le
  have heq := (natDegree_le_of_dvd hp hne').trans (roof_bound ..)
  rw [natDegree_mul (minpoly.ne_zero ha.isIntegral) (minpoly.ne_zero hb.isIntegral),hd,hd',
    ← two_mul] at heq
  exact heq

end StanleyM3.HFT.Low
