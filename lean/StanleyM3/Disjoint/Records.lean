module
public import StanleyM3.Disjoint.Start

/-! Actual varying segments. The raw and geometric starting orders
are minima over all rows, with no pairing of the lists assumed. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path HFT.High
open scoped Classical
variable {a m s c k b i e : ℕ} {l h u v : Multiset RTree} {x y : RTree}

def origRow (b j : ℕ) (x : RTree) := layer (lastSeg b x).P j
def geoRow (b j : ℕ) (x : RTree) := barR (origRow b j x)

structure Record (q : Alpha a m s c k l h u v) where
  b : ℕ
  d : ℕ
  raw : ℕ
  geo : ℕ
  lower : k ≤ b
  half : 2*b < a
  size : d ≤ b
  cut : ∀ x ∈ l+h, Consecutive x (b-d) b
  vary : ¬ Common (l+h) (lastSeg b)
  raw_pos : 0 < raw
  raw_le : raw ≤ geo
  geo_le : geo + 2 ≤ d
  raw_common : ∀ j < raw, Common (l+h) (origRow b j)
  geo_common : ∀ j < geo, Common (l+h) (geoRow b j)
  raw_change : ¬ Common (l+h) (origRow b raw)
  geo_change : ¬ Common (l+h) (geoRow b geo)

variable {q : Alpha a m s c k l h u v}

namespace Record
variable (r : Record q)

abbrev seg := lastSeg r.b
abbrev α := origRow r.b r.raw
abbrev γ := geoRow r.b r.geo

def disjoint := ∀ x ∈ l, ∀ y ∈ h, r.seg x ≠ r.seg y
def matched := l.map r.seg = h.map r.seg ∧ (l.map r.seg).Nodup

def new (e : ℕ) (x : RTree) := upper (Path.lower x r.b) e

/-- The first new variation as seen inside the current descendant.
The global half-order condition at b+e is deliberately absent. -/
structure Next (e : ℕ) : Prop where
  pos : 0 < e
  bounded : e ≤ r.geo
  inner : 2*e < a-r.b
  before : ∀ j < e, Common (l+h) (fun x => Path.code (Path.lower x r.b) j)
  vary : ¬ Common (l+h) (fun x => Path.code (Path.lower x r.b) e)

theorem positive : 0 < r.geo := r.raw_pos.trans_le r.raw_le
theorem geo_lt : r.geo < r.d := by have := r.geo_le; omega
theorem raw_lt : r.raw < r.d := r.raw_le.trans_lt r.geo_lt
theorem b_pos : 0 < r.b := q.positive.trans_le r.lower
theorem present (hx : x ∈ l+h) : Present x r.b := (r.cut _ hx).2.1

theorem segment_eq (hx : x ∈ l+h) :
    route x r.b = route x (r.b-r.d) ++ [r.seg x] ∧
    Path.lower x (r.b-r.d) = link (r.seg x) (Path.lower x r.b) ∧
    (r.seg x).order = r.d ∧ upper x r.b = Path.plug (route x (r.b-r.d)) (r.seg x) := by
  have he := lastSeg_eq (r.cut _ hx) (by rw [q.maximal _ hx]; have := r.half; omega)
  rwa [Nat.sub_sub_self r.size] at he

theorem order (hx : x ∈ l+h) : (r.seg x).order = r.d := (r.segment_eq hx).2.2.1

theorem lower_order (hx : x ∈ l+h) : (Path.lower x r.b).order = a-r.b := by
  have he := (r.present hx).add_order.trans (q.maximal _ hx)
  omega

theorem raw_agree (hx : x ∈ l+h) (hy : y ∈ l+h) : Agree r.raw (r.seg x).P (r.seg y).P :=
  fun _ hj => r.raw_common _ hj _ hx _ hy

theorem geo_agree (hx : x ∈ l+h) (hy : y ∈ l+h) :
    X^r.geo ∣ geom ((r.seg x).P-(r.seg y).P) := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [geom_coeff,layer_sub,map_sub,sub_eq_zero]
  exact r.geo_common _ hj _ hx _ hy

theorem geo_diff (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : r.seg x ≠ r.seg y) :
    ¬ X^(r.d-1) ∣ geom ((r.seg x).P-(r.seg y).P) := by
  intro he
  apply hn
  apply geometric_prefix ((r.order hx).trans (r.order hy).symm)
  intro j hj
  rw [← geom_coeff]
  exact X_pow_dvd_iff.mp he _ (by rwa [r.order hx] at hj)

end Record

/-- Earlier step lengths are bounded by the previous geometric order.
With strong = true the original order gives the sharper bound. -/
inductive Trail (q : Alpha a m s c k l h u v) (strong : Bool) : Record q → Prop
  | initial (r : Record q) (ht : r.b = k) : Trail q strong r
  | step {r t : Record q} (old : Trail q strong r) (adj : r.Next (t.b-r.b))
      (hs : strong = true → t.b-r.b ≤ r.raw) : Trail q strong t

theorem exists_record (q : Alpha a m s c k l h u v)
    (hk : k ≤ b) (hb : 2*b < a) (hi : i < b)
    (hc : ∀ x ∈ l+h, Consecutive x i b) (hv : ¬Common (l+h) (lastSeg b)) :
    ∃ r : Record q, r.b = b ∧ r.d = b-i := by
  have ho (x) (hx : x ∈ l+h) : (lastSeg b x).order = b-i :=
    (lastSeg_eq (hc x hx) (by rw [q.maximal _ hx]; omega)).2.2.1
  have hx : ∃ j, j < b-i-1 ∧ ¬Common (l+h) (geoRow b j) := by
    by_contra! hn
    apply hv
    intro x h₁ y h₂
    apply geometric_prefix ((ho x h₁).trans (ho y h₂).symm)
    intro j hj
    rw [layer_sub,map_sub,sub_eq_zero]
    exact hn j (by rwa [ho x h₁] at hj) x h₁ y h₂
  let g := Nat.find hx
  obtain ⟨hg,hg'⟩ := Nat.find_spec hx
  have hr : ∃ j, ¬Common (l+h) (origRow b j) := by
    refine ⟨g,?_⟩
    intro he
    exact hg' fun x h₁ y h₂ => congrArg barR (he _ h₁ _ h₂)
  let f := Nat.find hr
  have hfr : ¬Common (l+h) (origRow b f) := Nat.find_spec hr
  have hf : 0 < f := by
    by_contra! hn
    apply hfr
    intro x h₁ y h₂
    rw [origRow,origRow,Nat.eq_zero_of_le_zero hn,P_zero,P_zero]
  have hfg : f ≤ g := Nat.find_min' hr (fun he => hg' fun x h₁ y h₂ =>
    congrArg barR (he _ h₁ _ h₂))
  change g < b-i-1 at hg
  refine ⟨⟨b,b-i,f,g,hk,hb,by omega,by rw [Nat.sub_sub_self hi.le]; exact hc,
    hv,hf,hfg,by omega,?_,?_,hfr,hg'⟩,rfl,rfl⟩
  · exact fun j hj => not_not.mp (Nat.find_min hr hj)
  exact fun j hj => not_not.mp (fun he => Nat.find_min hx hj ⟨by omega,he⟩)

theorem Alpha.initial (q : Alpha a m s c k l h u v) :
    ∃ r : Record q, r.b = k ∧ r.disjoint := by
  obtain ⟨i,hi,hc⟩ := q.first_cut
  have he : ¬Common (l+h) (lastSeg k) := by
    obtain ⟨x,hx⟩ := q.exists_left
    obtain ⟨y,hy⟩ := q.swap.exists_left
    exact fun h => q.first_disjoint hx hy (h _ (by simp [hx]) _ (by simp [hy]))
  obtain ⟨r,hr,_⟩ := exists_record q le_rfl q.half hi hc he
  refine ⟨r,hr,?_⟩
  rw [Record.disjoint,Record.seg,hr]
  exact fun _ hx _ hy => q.first_disjoint hx hy

end StanleyM3.Disjoint
