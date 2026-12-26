module
public import StanleyM3.Three.Carry

/-! At the first differing weight, the lower omitted slice varies by
the negative of the path coefficient. The upper attachment retains
that coefficient because all earlier completions have positive cost. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

def event (x : RTree) (j : ℕ) (f : ℚ[X]) (i : ℕ) :=
  if j ≤ i ∧ Present x i then f else 0

def swing (x : RTree) (j n : ℕ) (f : ℚ[X]) (i : ℕ) :=
  event x j f i - event x j f (i-n)

theorem event_same (hp : Present x i) :
    event x j f i = if j ≤ i then f else 0 := by simp [event,hp]

theorem event_below (hi : i < j) : event x j f i = 0 := by
  rw [event,ite_eq_right (fun h => hi.not_ge h.1)]

namespace Source
variable (s₀ : Source p x y j d n f)
include s₀

theorem n_lt : n < k := by have := s₀.degree;have := s₀.small;omega
theorem j_pos : 0 < j := by have := s₀.late;have := q.positive;omega

omit s₀ in
theorem same_presence (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ p.b) :
    Present x i = Present y i := q.table.present q.maximal (by have := p.half;omega) _ hx _ hy

theorem upper_lead (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : i ≤ p.b) (hi' : 0 < i) (hp : Present x i) :
    (geom (upper x i).Q).coeff n - (geom (upper y i).Q).coeff n = event x j f i := by
  obtain ⟨r,hr⟩ := previous hp hi'
  have ha := p.half
  have ht := hr.2.2.1
  have hu := q.table.consecutive q.maximal (show 2*i < a by omega) hx hy hr
  have ho : (lastSeg i x).order = (lastSeg i y).order := by
    rw [(lastSeg_eq hr (by rw [q.maximal _ hx];omega)).2.2.1,
      (lastSeg_eq hu (by rw [q.maximal _ hy];omega)).2.2.1]
  have he := returns hx hy (j := r) (n := n) (by omega) hr.1
    (fun _ h => s₀.similar _ (by omega)) ho q
  have hh := he.coeff (Nat.lt_add_of_pos_left (lastSeg i x).order_pos)
  have h₁ : r+i ≤ x.order := by rw [q.maximal _ hx];omega
  have h₂ : r+i ≤ y.order := by rw [q.maximal _ hy];omega
  rw [returned,returned,← (lastSeg_eq hr h₁).2.2.2,← (lastSeg_eq hu h₂).2.2.2,
    ← path_step hr h₁,← path_step hu h₂,coeff_sub,coeff_sub] at hh
  rw [event_same hp,← s₀.value _ hi hp]
  linear_combination hh

theorem lower_lead (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ p.b) (hp : Present x i) :
    leafAt (Path.lower x i) n - leafAt (Path.lower y i) n = -event x j f i := by
  have ha := p.half
  have hk := q.half
  have hs : Close n (pathProd x i) (pathProd y i) := (s₀.similar i hi).product
  have hl := lower_close q hx hy (by omega) hp s₀.n_lt.le hs
  have hh (z) (hz : z ∈ l+h) (hu : Present z i) :
      Close k (geom z.P) (pathProd z i * geom (Path.lower z i).P) := by
    rw [pathProd,← map_mul]
    exact geom_close ((remove_path hu).mono (by rw [q.maximal _ hz];omega))
  have he := ((hh _ hx hp).symm.trans (geom_close
    (show Agree k x.P y.P from fun r hr => q.common r hr _ hx _ hy))).trans
      (hh _ hy ((same_presence hx hy hi).mp hp))
  have h₀ := hs.edge (geom (Path.lower x i).P)
  have h₁ := hl.edge (pathProd y i)
  rw [he.coeff s₀.n_lt,s₀.value i hi hp,geom_zero (P_zero _),mul_one] at h₀
  rw [mul_comm _ (pathProd y i),mul_comm _ (pathProd y i),path_zero,mul_one] at h₁
  rw [leafAt,leafAt,event_same hp]
  linear_combination -h₀ - h₁

end Source
end StanleyM3.Three

