module
public import StanleyM3.Gamma.Profiles

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path
variable {t : Fin m → Fr} {r z : RTree}

theorem plug_span (ho : ∀ i, (x i).order=d) {P : List RTree}
    (h : ∀ n < d, Span t 1 (fun i => entry n (plug P (x i)).P)) (hn : n < d) :
    Span t 1 (fun i => entry n (x i).P) := by
  have he (i) : entry n (x i).P =
      ∑ j ∈ range (n+1), emb (invLayer (off P) (n-j))*entry j (plug P (x i)).P := by
    have hv := quotient_congr (truncate_path P (x i)) (off P) (hn.trans_eq (ho i).symm)
    rw [quotient_mul _ (off_zero P)] at hv
    rw [entry,← hv,quotient,map_sum]
    exact sum_congr rfl fun _ _ => map_mul _ _ _
  simp only [he]
  exact Span.sum (f:=fun j i => emb (invLayer (off P) (n-j))*entry j (plug P (x i)).P)
    fun j hj => (h j (by have := mem_range.mp hj;omega)).scale _

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem old_common (hr : r ∈ l+h) (hz : z ∈ l+h) :
    Agree k (earlier r j) (earlier z j) := by
  have hv := p.between hr hz
  have hb := p.half
  have h₁ := g.maximal _ hr
  have h₂ := g.maximal _ hz
  apply agree_sum
  intro d hd
  obtain ⟨hp,hl⟩ := mem_Ico.mp hd
  have hu : d ≤ j-1 := by omega
  by_cases h : j-d < k
  · have hh : Agree k r.P z.P := fun i hi => g.failure.prefix i hi r hr z hz
    rw [term,term]
    by_cases hs : Present r d
    · rw [ite_eq_left hs,ite_eq_left ((hv.present d hu).mp hs),hv.upper d hu hp hs,
        hv.product_eq hu (by omega),quotient_congr hh _ h]
      exact Agree.refl _ _
    rw [ite_eq_right hs,ite_eq_right (mt (hv.present d hu).mpr hs)]
    exact Agree.refl _ _
  have ha (x : RTree) (hx : x.order=a) : Agree k (term x j d) 0 := by
    rw [term_eq_piece hl.le (by omega),piece]
    split
    · exact ((weight_pure (layer_pure _ _)).low.mono (le_of_not_gt h)).vanish_right _
    exact Agree.refl _ _
  exact (ha _ h₁).trans (ha _ h₂).symm

theorem types_affine (hp : Present g.base j) (hn : n < k) :
    Span (pts k x) 1 (fun i => entry n (upper (x i) j).P) := by
  have hv (i) : entry n (upper (x i) j).P =
      entries (slope (a-j) ∘ x) n i - entry n (earlier g.base j) := by
    have hx := g.left _ (p.memL i)
    have h₁ := (p.present_all (p.inL i)).mpr hp
    rw [entries,Function.comp_apply,slope,← E_eq hx,firstmark _ p.positive (p.half.trans_eq hx.symm),
      ite_eq_left h₁,entry,entry,entry,Connected.layer_add,Connected.layer_add,
      p.old_common (p.inL i) (show g.base ∈ l+h by simp [g.mem]) n hn,
      upper_low _ (hn.trans p.past),add_zero,truncate_Q _ _ (by
        rw [h₁.upper_order p.positive];exact hn.trans p.past),map_add,add_sub_cancel_left]
  simp only [hv]
  exact (p.slopes_affine hn).sub (Span.constant ..)

theorem common_left (i t : Fin m) : code (x i) j = code (x t) j := by
  by_cases hp : Present g.base j
  · choose U hU he using fun r => p.above_base hp (p.inL r)
    have hv (n) (hn : n < j-b) : Span (pts k x) 1 (fun i => entry n (plug (route g.base b) (U i)).P) := by
      simp only [← he]
      exact p.types_affine hp (hn.trans_le p.last_layer)
    have hs := profile_rigid g.three p.distinct hU (fun _ hn => plug_span hU hv hn)
    rw [Path.code,Path.code,ite_eq_left ((p.present_all (p.inL i)).mpr hp),
      ite_eq_left ((p.present_all (p.inL t)).mpr hp),he,he,hs i t]
  rw [Path.code,Path.code,ite_eq_right (mt (p.present_all (p.inL i)).mp hp),
    ite_eq_right (mt (p.present_all (p.inL t)).mp hp)]

theorem all_upper : CommonUpper (l+h) j := by
  intro d hd hd'
  rcases hd.eq_or_lt with rfl|hd
  · let i : Fin m := ⟨0,by have := g.three;omega⟩
    have hv (z) (hz : z ∈ l+h) : code z d = code (x i) d := by
      obtain ⟨r,hr|hr⟩ := p.all hz
      · rw [← hr];exact p.common_left _ _
      rw [← hr,p.paired];exact p.common_left _ _
    exact fun r hr z hz => (hv r hr).trans (hv z hz).symm
  exact p.prior d (by omega) hd'

theorem earlier_q : j < q := p.early.lt_of_ne (by
  intro h;subst j;exact p.no_common p.half p.all_upper)

end Gate

end StanleyM3.Gamma
