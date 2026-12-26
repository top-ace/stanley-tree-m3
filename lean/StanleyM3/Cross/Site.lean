module
public import StanleyM3.Cross.NewFrame

/-! A paired position whose off-diagonal contacts have lost g units. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)


structure Site (a m s c k w H j g : ℕ) (l h u v : Multiset RTree)
    (x y : Fin m → RTree) : Prop extends Opening a m s c k w H l h u v x y where
  later : k ≤ j
  short : 2*j<a
  cost_bound : g ≤ H
  present_j : ∀ z ∈ l+h,Present z j
  matched : ∀ i,slope (a-j) (x i)=slope (a-j) (y i)
  contacts : ∀ i t : Fin m,i ≠ t →
    Starts (heights k x i t-g) (slope (a-j) (x i)-slope (a-j) (x t))

def fee (m w g : ℕ) := w-(m-1)*g

theorem Record.site (q : Record a m s c k w H J d e l h u v x y W P) :
    Site a m s c k w H J (H-e) l h u v x y :=
  ⟨q.toOpening,q.endpoint,q.half_J,Nat.sub_le ..,q.present_J,q.slope_pair,fun _ _ hi =>
    q.slope_contact hi⟩

variable {g : ℕ}

theorem Step.site (q : Step a m s c k w H J d e δ g l h u v x y W P) :
    Site a m s c k w H (J+δ) g l h u v x y := by
  refine ⟨q.toOpening,q.endpoint.trans (Nat.le_add_right ..),q.next_half,q.gain_bound.le,
    fun _ hz => q.actual hz,?_,?_⟩
  · rw [← Nat.sub_sub];exact q.paired_next
  rw [← Nat.sub_sub];exact q.contact

variable (p₀ : Site a m s c k w H j g l h u v x y)
include p₀

theorem Site.j_pos : 0<j := p₀.positive.trans_le p₀.later

theorem Site.j_free : Free a j (rate a j) := by
  refine ⟨p₀.j_pos,p₀.short,by simp [rate],by simp [rate],fun i h₁ h₂ => ?_⟩
  simp [rate,h₁,h₂]

theorem Site.j_one (hz : z ∈ l+h) : number z (a-j)=1 := by
  have hh := indicator z p₀.j_pos (p₀.short.le.trans_eq (p₀.maximal _ hz).symm)
  rwa [p₀.maximal z hz,ite_eq_left (p₀.present_j _ hz)] at hh

theorem Site.available :
    ∃ n,Book a m s j l h u v (rate a j) n 1 0 := by
  obtain ⟨z,hz⟩ := p₀.exists_left
  obtain ⟨n,ε,η,hh⟩ := p₀.book p₀.j_free
    (fun z hz z' hz' => (p₀.j_one hz).trans (p₀.j_one hz').symm)
  have he : ε=1 := (hh.counts z (by simp [hz])).symm.trans (p₀.j_one (by simp [hz]))
  have hn : η=0 := by by_contra ht;exact (hh.extra ht).1 p₀.cancel_small
  exact ⟨n,by rwa [he,hn] at hh⟩

theorem Site.fee_eq : fee m w g+(m-1)*g=w := by
  have hm := p₀.three
  have hk := Nat.mul_le_mul (Nat.sub_le m 1) (p₀.cost_bound.trans p₀.hlt.le)
  have hw := p₀.roomy
  exact Nat.sub_add_cancel (by omega)

theorem Site.less : fee m w g<a := (Nat.sub_le ..).trans_lt p₀.aw

theorem Site.no_top (ht : d+n=m) : mix a (a-j) d n (core l h) = 0 := by
  have hb : a < 2*(a-j) := by have := p₀.short;omega
  rw [core,mix_sub,mix_top p₀.left hb (ht.trans p₀.lenL.symm),
    mix_top p₀.right hb (ht.trans p₀.lenR.symm),sel,sel,← p₀.paired.left,← p₀.paired.right,
    Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,p₀.matched,sub_self]

theorem Site.weights (i : Fin m) :
    orders x y i + ∑ t ∈ univ.erase i,(heights k x i t-g) = fee m w g := by
  apply Nat.add_right_cancel (m:=(m-1)*g)
  rw [p₀.fee_eq,← p₀.toOpening.weights i]
  have hh : (m-1)*g=∑ _t ∈ univ.erase i,g := by simp
  rw [add_assoc,hh,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun t ht => Nat.sub_add_cancel
    (p₀.cost_bound.trans (p₀.between (mem_erase.mp ht).1.symm).1)

end StanleyM3.Cross
