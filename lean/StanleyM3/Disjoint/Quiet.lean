module
public import StanleyM3.Disjoint.Corrections
public import StanleyM3.Disjoint.AlphaOrder

/-! The two marks used if the current record is followed by no variation.
The third index is the preceding record, or the constant root derivative
at the initial step. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open Obstruction (skipCost skipCost_coeff)
open MvPolynomial (pderiv)
variable {a m s c k n i j f t e : ℕ} {l h u v : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r r' : Record q} {strong : Bool}
variable {V : RTree → Series} {S : Finset ℕ} {d : ℕ → ℕ}

abbrev Gen (l h : Multiset RTree) (k : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) :=
  Generated (l+h) (geoA k) S (geoB d)

abbrev Residues (l h : Multiset RTree) (k : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) :=
  Generated (l+h) (Head ℚ[X] (geoA k)) S (fun i => Head ℚ[X] (geoB d i))

namespace Record
variable (r : Record q)

def select (j : ℕ) : Finset ℕ := insert j (r.marks r.geo)
def rate (j t : ℕ) (i : ℕ) := if i=j then t else r.geo
abbrev E₀ (x : RTree) := skipCost r.geo (r.slope x)
abbrev B₀ (x : RTree) := skipCost r.geo (r.B r.geo x)
abbrev Γ (x : RTree) : Series := C (r.γ x)

theorem generate_E (hs : a-r.b ∈ S) (hd : d (a-r.b) = r.geo) :
    Gen l h k S d r.E₀ := by
  apply (Generated.slope _ hs).congr
  intro x hx
  rw [geoB,hd,E₀,slope,markAt,E_eq (q.maximal _ hx)]

theorem generate_B (hs : a-(r.b+r.geo) ∈ S) (hd : d (a-(r.b+r.geo)) = r.geo) :
    Gen l h k S d r.B₀ := by
  apply (Generated.slope _ hs).congr
  intro x hx
  rw [geoB,hd,B₀,B,markAt,E_eq (q.maximal _ hx)]

theorem generate_gamma (tr : Trail q strong r) (hs : a-r.b ∈ S) (hd : d (a-r.b) = r.geo) :
    Residues l h k S d r.Γ := by
  obtain ⟨x,hx⟩ := q.exists_left
  apply (Generated.slope _ hs).difference _ ⟨x,by simp [hx]⟩
  intro y hy z hz
  rw [Γ,Γ,← map_sub,Head,geoB,Head,geoB,hd,skipCost_coeff,skipCost_coeff,Nat.add_zero,
    ← map_sub]
  have he := (r.slope_difference tr hy hz).coeff r.geo_lt
  rw [coeff_sub,coeff_sub,slope,slope,markAt,markAt,E_eq (q.maximal _ hy),
    E_eq (q.maximal _ hz)] at he
  exact congrArg C ((r.leading tr.prior hy hz).symm.trans he.symm)

theorem quiet_agree (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.geo (r.B r.geo y) (r.B r.geo x) := by
  have hh := B_difference tr hb le_rfl hx hy
  rw [r.corrected_common tr hs le_rfl hb.inner _ hy _ hx,sub_self,mul_zero,Close,sub_zero] at hh
  exact hh

theorem quiet_quad (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    r.quad r.geo y = r.quad r.geo x :=
  quad_eq tr hb le_rfl hx hy (r.corrected_common tr hs le_rfl hb.inner _ hy _ hx)

end Record

structure EarlierPlan (r : Record q) (j t : ℕ) (V : RTree → Series) : Prop where
  high : a-r.b < j
  upper : j ≤ a
  limit : t ≤ k
  common : ∀ x ∈ l+h, ∀ y ∈ l+h, Close t (deriv j x) (deriv j y)
  coefficient : Residues l h k (r.select j) (r.rate j t) V
  paid : ∀ x ∈ l+h, X^(r.d-r.geo) ∣ V x
  formula : ∀ x ∈ l+h, ∀ y ∈ l+h,
    Close (r.d+r.geo) (r.slope x - r.slope y) (r.L x - r.L y + X^r.geo * (V x - V y))

theorem earlier_initial (he : r.b=k) :
    EarlierPlan r a 0 (fun x => X^(k-r.geo) * C (leafAt x k)) := by
  have := r.half
  have := r.b_pos
  have := r.size
  have := r.geo_lt
  refine ⟨by omega,le_rfl,Nat.zero_le _,fun x _ y _ => by simp [Close],?_,?_,?_⟩
  · apply Generated.scale
    apply Generated.base.congr
    intro x hx
    rw [Head,geoA,skipCost_coeff,add_zero,leafAt,geom_coeff,geom_coeff,
      truncate_Q x k (by rw [q.maximal _ hx]; omega)]
  · intro x _
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  intro x hx y hy
  rw [r.slope_initial he hx hy,← mul_sub,← map_sub,← mul_assoc (X^r.geo),← pow_add,
    Nat.add_sub_of_le (by omega : r.geo ≤ k),mul_comm (X^k)]
  exact Close.refl ..

theorem earlier_later (nt : r'.Next e) (he : r.b=r'.b+e) (tr : Trail q strong r')
    (z : RTree) (hz : z ∈ l+h) :
    EarlierPlan r (a-r'.b) r'.geo
      (fun x => X^(e-r.geo) * r'.correction e z * r'.Γ x) := by
  have := r.half
  have := nt.pos
  have := (nt.spacing he).1
  have := r.geo_lt
  refine ⟨by omega,Nat.sub_le ..,tr.geo_lt.le,?_,?_,?_,?_⟩
  · intro x hx y hy
    have hh := r'.slope_agree tr hx hy
    rwa [Record.slope,Record.slope,markAt,markAt,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy)] at hh
  · exact Generated.scale _ (r'.generate_gamma tr (mem_insert_self ..) (by simp [Record.rate]))
  · intro x _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  intro x hx y hy
  rw [← mul_sub,Record.Γ,Record.Γ,← map_sub,← mul_assoc (X^r.geo),← mul_assoc (X^r.geo),
    ← pow_add,Nat.add_sub_of_le (by omega : r.geo ≤ e),mul_comm _ (C _),← mul_assoc (C _)]
  exact nt.slope_later he tr hx hy hz

theorem plan (tr : Trail q strong r) : ∃ j t V, EarlierPlan r j t V := by
  obtain ⟨z,hz⟩ := q.exists_left
  cases tr with
  | initial r he => exact ⟨_,_,_,earlier_initial he⟩
  | @step r' _ old adj _ =>
    exact ⟨_,_,_,earlier_later adj (by have := adj.pos; omega) old z (by simp [hz])⟩


namespace EarlierPlan
variable (p₀ : EarlierPlan r j t V)
include p₀

theorem slope_mark : Gen l h k (r.select j) (r.rate j t) r.E₀ :=
  r.generate_E (by simp [Record.select,Record.marks])
    (by simp [Record.rate,p₀.high.ne])

theorem new_mark : Gen l h k (r.select j) (r.rate j t) r.B₀ :=
  r.generate_B (by simp [Record.select,Record.marks]) (by
    have := p₀.high
    rw [Record.rate,ite_eq_right (by omega)])

theorem gamma (tr : Trail q strong r) : Residues l h k (r.select j) (r.rate j t) r.Γ :=
  r.generate_gamma tr (by simp [Record.select,Record.marks])
    (by simp [Record.rate,p₀.high.ne])

theorem moments (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) :
    Joint l h k m (geoA k) (r.select j) (geoB (r.rate j t)) := by
  have hb := local_budget tr hd r.positive le_rfl
  have := hb.third
  have := hb.outer
  have := p₀.high
  have := p₀.upper
  have := p₀.limit
  have := tr.geo_lt
  have limits (i) (hi : i ∈ r.select j) :
      a-(r.b+r.geo) ≤ i ∧ i ≤ a ∧ (a-r.b ≤ i ∨ i=a-(r.b+r.geo)) := by
    simp only [Record.select,Record.marks,mem_insert,mem_singleton] at hi
    omega
  apply geo_moments q
  · intro i _
    rw [Record.rate]
    split <;> omega
  · intro i hi; have := limits i hi; omega
  · intro x hx y hy i hi
    rw [map_sub,map_sub,Record.rate]
    split
    · rename_i he; subst i; exact p₀.common x hx y hy
    · rename_i he
      simp only [Record.select,Record.marks,mem_insert,mem_singleton,he,false_or] at hi
      rcases hi with rfl|rfl
      · have hh := r.slope_agree tr hx hy
        rwa [Record.slope,Record.slope,markAt,markAt,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy)] at hh
      have hh := r.quiet_agree tr hs hb hy hx
      rwa [Record.B,Record.B,markAt,markAt,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy)] at hh
  intro x hx y hy i hi u hu
  have := limits i hi
  have := limits u hu
  rw [map_sub,map_sub,map_sub,sub_eq_zero]
  by_cases h : a < i+u
  · rw [quadratic_zero (q.maximal x hx) h (by omega),
      quadratic_zero (q.maximal y hy) h (by omega)]
  rw [show i = a-(r.b+r.geo) by omega,show u = a-(r.b+r.geo) by omega]
  exact r.quiet_quad tr hs hb hy hx

end EarlierPlan


end StanleyM3.Disjoint
