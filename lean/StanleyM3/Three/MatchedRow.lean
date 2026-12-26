module
public import StanleyM3.Three.FullMarks

/-! Before substituting a root, the first full polynomial layer is
the square of the current mark times the signed linear form, with
one common multiplier whose cleared value is nonzero. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open HighCol (At)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]} {w : ℕ}

structure CubicRow (a b n w : ℕ) (l h u v : Multiset RTree)
    (g : ℕ → ℚ[X]) (H : R) : Prop where
  half : 2*b < a
  pos : 0 < b
  ne : clearMarks H ≠ 0
  low : X^w ∣ free (window a b) (delta l h u v)
  value : (free (window a b) (delta l h u v)).coeff w =
    StanleyM3.p (a-b)^2 * (linearMarks a b n g * H)

theorem matched_other (hp : p.matched) (hx : x ∈ l) :
    ∃ y t, y ∈ h ∧ h = y ::ₘ t ∧ p.seg x = p.seg y ∧
      t.card = 2 ∧ ∀ z ∈ t, z ∈ l+h ∧ p.seg z ≠ p.seg x := by
  have he : p.seg x ∈ h.map p.seg := by rw [← hp.1];exact Multiset.mem_map_of_mem _ hx
  obtain ⟨y,hy,hs⟩ := Multiset.mem_map.mp he
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hy
  have hn := hp.2
  rw [hp.1,congrArg (Multiset.map p.seg) ht,Multiset.map_cons,Multiset.nodup_cons] at hn
  have hc := q.lenR
  rw [ht,Multiset.card_cons] at hc
  refine ⟨y,t,hy,ht,hs.symm,by omega,?_⟩
  intro z hz
  exact ⟨Multiset.mem_add.mpr (.inr (by rw [ht];exact Multiset.mem_cons_of_mem hz)),
    fun e => hn.1 (Multiset.mem_map.mpr ⟨z,hz,e.trans hs.symm⟩)⟩

theorem leading_matched (q : Alpha a 3 s c k l h u v) (hx : x ∈ l) (ha : 2*b < a) (hb : 0 < b)
    {g : ℕ → ℚ[X]} {D : R}
    (he : At (array (window a b) h x) w
      (-(StanleyM3.p (a-b)^2*(linearMarks a b n g*D)))) :
    Leading a l h u v (window a b) w := by
  apply root_lift q hx (all_tall ha hb) he.dvd
  rw [he.coeff,High,map_neg]
  have hu (F:R[X]) (hf : X^3 ∣ F) : X^3 ∣ -F := dvd_neg.mpr hf
  refine hu _ ?_
  rw [map_mul,map_pow,cost_p,tallyMark,
    ite_eq_left (earlier_window a b).mem,pow_one,mul_pow,map_mul,
    show 3 = 2+1 by decide,pow_add]
  exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_of_dvd_left (marks_positive ..) _)

theorem matched_row (tr : Journey q p) (hp : p.matched) (hx : x ∈ l) :
    ∃ y j d n f w H, Source p x y j d n f ∧ y ∈ h ∧ p.seg x = p.seg y ∧
      w ≤ n+2*(p.d-2) ∧ CubicRow a p.b n w l h u v (swing x j n f) H := by
  obtain ⟨y,t,hy,ht,hs,hc,hv⟩ := matched_other hp hx
  obtain ⟨j,d,n,f,hf⟩ := tr.source hx hy
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  obtain ⟨i,g,_,hi,hg,hg'⟩ := old_product tr.trail hx' hv
  rw [hc] at hi hg'
  let S := window a p.b
  let B := stamp i g
  let H := B * (free S (forest v)).coeff 0
  have he : At (array S h x) (n+i)
      (-(StanleyM3.p (a-p.b)^2*(linearMarks a p.b n (swing x j n f)*B))) := by
    have h₁ := hf.paired_factor hx' hy'
    have h₂ : At (entries S y - entries S x) n (-(linearMarks a p.b n (swing x j n f))) := by
      rw [← neg_sub]
      exact ⟨dvd_neg.mpr h₁.dvd,by rw [coeff_neg,h₁.coeff]⟩
    rw [congrArg (fun t => array S t x) ht,array,HighCol.cross_cons]
    convert h₂.mul (hg' S (earlier_window ..)) using 1
    unfold B;ring
  have hl := leading_matched (q := q) hx p.half p.b_pos he
  refine ⟨y,j,d,n,f,n+i,H,hf,hy,hs,by omega,p.half,p.b_pos,?_,hl.full_low,?_⟩
  · unfold H B S
    rw [map_mul,clear_stamp,clear_coeff ((earlier_window ..).above p.half p.b_pos),
      geom_zero (forest_bound v).2,mul_one]
    exact hg
  rw [hl.full_value q.toPair hx he.dvd,he.coeff,neg_neg]
  unfold H S;ring

end StanleyM3.Three

