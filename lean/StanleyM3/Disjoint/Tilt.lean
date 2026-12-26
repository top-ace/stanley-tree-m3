module
public import StanleyM3.Disjoint.Band

/-! Absorb a paired earlier correction into the slope. This changes
the slope only from order d onwards, while its product with the
remaining paired error starts at d+e. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
variable {A B U V F' G' : Series}

theorem tilt (hu : Close d U F) (h₀ : F.coeff 0 = 1) (hd : 0 < d)
    (hv : Close (d+e) (V-U) (G-F)) (hc : Close e G F) :
    ∃ T : Series, Close d T 1 ∧ Close (d+e) (T * U) F ∧ Close (d+e) (T * V) G := by
  have hp := (hu.coeff hd).trans h₀
  obtain ⟨I,hi⟩ := Conv.unit_approx (d+e) hp
  have he : Close (d+e) (I*F*U) F := by
    rw [mul_right_comm]
    simpa only [one_mul] using hi.mul_right F
  have ht : Close d (I*F) 1 := by
    apply Close.cancel (A := U) _ (hp.trans_ne one_ne_zero)
    rw [mul_comm U,mul_one]
    exact (he.mono (by omega)).trans hu.symm
  refine ⟨I*F,ht,he,?_⟩
  have hg := (hv.mul_left (I*F)).trans (ht.times hc)
  rw [mul_sub,one_mul] at hg
  simpa only [sub_add_cancel] using hg.add he

theorem reach_congr {T S : Fin m → Series} (hs : Function.Injective S)
    (hb : ∀ i j, reach S i j < e) (hc : ∀ i, Close e (T i) (S i)) :
    Function.Injective T ∧ reach T = reach S := by
  have hh (i j) (hij : i ≠ j) :
      T i-T j ≠ 0 ∧ reach T i j = reach S i j := by
    have he := (hc i).sub (hc j)
    have hn : (T i-T j).coeff (reach S i j) ≠ 0 := by
      rw [he.coeff (hb i j)]
      exact trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr (hs.ne hij))
    refine ⟨fun hz => hn (by rw [hz,coeff_zero]),order_at ?_ hn⟩
    exact (he.mono (hb i j).le).dvd (X_pow_dvd_iff.mpr fun _ ht =>
      coeff_eq_zero_of_lt_natTrailingDegree ht)
  refine ⟨fun i j h => by_contra fun hij => (hh i j hij).1 (sub_eq_zero.mpr h),?_⟩
  funext i j
  by_cases he : i=j
  · subst j; simp [reach]
  exact (hh i j he).2

abbrev Record.Linear (r : Record q) (e : ℕ) (U : RTree → Series) :=
  Generated (l+h) (geoA 1) (r.markBand e) deriv U

def SameAt (r : Record q) (e : ℕ) (X₀ Y₀ : Fin m → RTree) :=
  e = r.geo → ∀ i, r.γ (Y₀ i) = r.γ (X₀ i)

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

omit g in
theorem B_linear (hj : j ≤ e) : r.Linear e (r.B j) :=
  (Generated.slope _ (mem_band hj)).congr (fun _ hx => deriv_B _ hx _)

theorem pair_tilt {U : RTree → Series} (ha : SameAt r e X₀ Y₀)
    (hc : ∀ x ∈ l+h, Close r.d (U x) (r.L x))
    (hv : ∀ i, Close (r.d+e) (U (Y₀ i)-U (X₀ i)) (r.L (Y₀ i)-r.L (X₀ i)))
    (i : Fin m) :
    ∃ T : Series, Close e T (names r e X₀ i) ∧
      Close (r.d+e) (r.B e (X₀ i)) (T * U (X₀ i)) ∧
      Close (r.d+e) (r.B e (Y₀ i)) (T * U (Y₀ i)) := by
  have hd := r.positive.trans r.geo_lt
  have hh := g.next.bounded
  obtain ⟨T,hT,hx,hy⟩ := tilt (hc _ (g.left_all i)) (path_zero ..) hd
    (hv i) (((g.touch i).L_close g.trail).mono (hh.trans (g.touch i).low))
  let S := r.corrected e (X₀ i) - r.defect e (X₀ i)
  have hs : Close e S (names r e X₀ i) := by
    rw [Close,show S = _ from rfl,names,sub_right_comm,sub_self,zero_sub,dvd_neg,Record.defect]
    split
    · exact dvd_mul_left _ _
    exact dvd_zero _
  refine ⟨T*S,?_,?_,?_⟩
  · simpa only [one_mul] using (hT.mono (hh.trans r.geo_lt.le)).mul hs
  · rw [mul_right_comm]
    exact (r.corrected_transfer (g.left_all i) g.cost.outer).trans (hx.symm.mul_right _)
  have hv' : r.defect e (Y₀ i) = r.defect e (X₀ i) := by
    unfold Record.defect
    split
    · rename_i he
      rw [ha he]
    rfl
  have he := r.corrected_transfer (g.right_all i) g.cost.outer
  rw [g.rightName,hv'] at he
  rw [mul_right_comm]
  exact he.trans (hy.symm.mul_right _)

theorem impossible {U : RTree → Series} (ha : SameAt r e X₀ Y₀) (hu : r.Linear e U)
    (hc : ∀ x ∈ l+h, Close r.d (U x) (r.L x))
    (hv : ∀ i, Close (r.d+e) (U (Y₀ i)-U (X₀ i)) (r.L (Y₀ i)-r.L (X₀ i))) : False := by
  choose T hT hB using g.pair_tilt ha hc hv
  obtain ⟨hin,hr⟩ := reach_congr g.injective g.bound hT
  have hd := r.positive.trans r.geo_lt
  have hU (x) (hx : x ∈ l+h) := ((hc _ hx).coeff hd).trans (path_zero ..)
  have h₀ : Criterion r.d e w X₀ Y₀ T U (r.B e) := by
    refine ⟨by have := q.three; omega, hin,fun i j => by rw [hr]; exact (g.bound _ _).le,
      fun i => ⟨hU _ (g.left_all i),hU _ (g.right_all i)⟩,hB,?_⟩
    intro i
    have ht := g.touch i
    have hp := ht.high
    refine ⟨p₀ i,by omega,by rw [hr]; exact g.total i,?_,?_⟩
    · exact Close.symm (((hv i).mono (by omega)).dvd (ht.L_close g.trail))
    rw [← neg_sub,coeff_neg,neg_ne_zero,(hv i).coeff (by omega),ht.L_head g.trail]
    exact ht.hit
  exact h₀.impossible g.toIndex g.moments hu (B_linear le_rfl)

end Duo

theorem Generated.replace_base {K : Type} [CommRing K] {ι : Type}
    {s : Multiset RTree} {A A' F : RTree → K} {B : ι → RTree → K} {S : Finset ι}
    (hh : Generated s A S B F) (ha : Generated s A' S B A) : Generated s A' S B F := by
  induction hh with
  | base => exact ha
  | one => exact Generated.one
  | slope i hi => exact Generated.slope i hi
  | scale c _ ih => exact Generated.scale c ih
  | add _ _ ih ih' => exact ih.add ih'
  | congr _ he ih => exact ih.congr he

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem initial (hb : r.b=k) (ha : SameAt r e X₀ Y₀) : False := by
  obtain ⟨L,hL,hc⟩ := g.next.affpath hb (S := r.markBand e) (fun _ hj => mem_band hj.le)
  exact g.impossible ha (hL.replace_base (generated_Q q _))
    (fun _ hx => (hc _ hx).mono (by omega))
    (fun i => (hc _ (g.right_all i)).sub (hc _ (g.left_all i)))

theorem later (old : Trail q false t) (adj : t.Next (r.b-t.b))
    (ha : SameAt r e X₀ Y₀) (hp : SameAt t (r.b-t.b) X₀ Y₀) : False := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let H z := r.slope z + (r.L x-r.slope x)
  have hh : r.Linear e H := (B_linear (Nat.zero_le _)).add (Generated.const _)
  refine g.impossible ha hh ?_ ?_
  · intro y hy
    have he := r.slope_difference g.trail hy hx'
    rw [Close,show H y - _ = (r.slope y-r.slope x) - (r.L y-r.L x) by unfold H; ring]
    exact he
  intro i
  have ht : r.b=t.b+(r.b-t.b) := by have := adj.pos; omega
  have he := adj.slope_later ht old (g.right_all i) (g.left_all i) hx'
  have hv : C (t.γ (Y₀ i)-t.γ (X₀ i))*X^(r.b-t.b)*t.correction (r.b-t.b) x = 0 := by
    rw [Record.correction]
    split
    · rename_i h
      rw [hp h,sub_self,map_zero,zero_mul,zero_mul]
    rw [mul_zero]
  rw [hv,add_zero] at he
  rw [show H _ - H _ = r.slope (Y₀ i)-r.slope (X₀ i) from add_sub_add_right_eq_sub _ _ _]
  exact he.mono (Nat.add_le_add_left g.next.bounded _)

end Duo

end StanleyM3.Disjoint
