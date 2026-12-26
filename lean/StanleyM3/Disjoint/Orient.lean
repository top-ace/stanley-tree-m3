module
public import StanleyM3.Disjoint.Width

/-! Application of the lifting lemma to either choice of the earlier
slope, retaining the current slope as third column. -/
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
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ}
variable {P Q : Fin m → Fin m}

theorem deriv_old (r : Record q) (hx : x ∈ l+h) :
    deriv (a-r.b) x = r.slope x := by
  rw [deriv,Record.slope,markAt,E,q.maximal _ hx]

theorem cross_early (tr : Trail q false r) (hd : r.disjoint)
    (hx : x ∈ l) (hy : y ∈ h) :
    ¬ Close (k-(r.geo+1)+1) (oldColumn r x) (oldColumn r y) := by
  intro hh
  have he := skip_back (r.slope_agree tr (x:=x) (y:=y) (by simp [hx]) (by simp [hy])) hh
  obtain ⟨i,ht⟩ := cross_contact tr hd hx hy
  exact ht.hit (X_pow_dvd_iff.mp he.symm _ (by have := ht.bound tr;omega))

structure View (r : Record q) (t : Record q) : Prop where
  trail : Trail q false t
  disjoint : t.disjoint
  le : t.b ≤ r.b
  geo : r.geo ≤ t.geo
  same : t.b=r.b → r.geo=t.geo

def tag (r t : Record q) (e : ℕ) : Finset ℕ := {a-(r.b+e),a-t.b,a-r.b}
def chargeAt (r t : Record q) (e σ : ℕ) (i : ℕ) :=
  if i=a-(r.b+e) then σ else if i=a-t.b then t.geo else r.geo

theorem Twin.of_equal {f g : RTree → Series} (hf : Twin n X₀ Y₀ P Q f)
    (h₁ : ∀ i, f (X₀ i)=g (X₀ i)) (h₂ : ∀ i, f (Y₀ i)=g (Y₀ i)) :
    Twin n X₀ Y₀ P Q g := by
  intro i j
  simpa only [h₁,h₂] using hf i j

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem panel (hσ : Width r e σ X₀) (v : View r t) :
    ∃ f g h₀ : RTree → Series, Panel q (t.geo+1) (tag r t e) (chargeAt r t e σ) f g h₀ ∧
      (∀ x ∈ l+h, f x=newColumn r e σ x) ∧ (∀ x ∈ l+h, g x=oldColumn t x) ∧
      (∀ x ∈ l+h, h₀ x=oldColumn r x) := by
  let d := chargeAt r t e σ
  have hb := g.half
  have he := g.next.pos
  have ho := v.le
  have hg := v.geo
  have hs := hσ.bound
  have hc := g.next.bounded
  have h₁ : d (a-(r.b+e))=σ := by simp [d,chargeAt]
  have h₂ : d (a-t.b)=t.geo := by
    rw [show d = chargeAt r t e σ from rfl,chargeAt,ite_eq_right (by omega),ite_eq_left rfl]
  have h₃ : d (a-r.b)=r.geo := by
    rw [show d = chargeAt r t e σ from rfl,chargeAt,ite_eq_right (by omega)]
    split
    · exact (v.same (by omega)).symm
    rfl
  have h₁' (x) (hx : x ∈ l+h) : geoB d (a-(r.b+e)) x = newColumn r e σ x := by
    change skipCost _ (deriv _ _) = _
    rw [h₁,deriv_B r hx]
  have h₂' (x) (hx : x ∈ l+h) : geoB d (a-t.b) x = oldColumn t x := by
    change skipCost _ (deriv _ _) = _
    rw [h₂,deriv_old t hx]
  have h₃' (x) (hx : x ∈ l+h) : geoB d (a-r.b) x = oldColumn r x := by
    change skipCost _ (deriv _ _) = _
    rw [h₃,deriv_old r hx]
  refine ⟨_,_,_,⟨Nat.succ_pos _,v.trail.geo_lt,?_,?_,?_,?_,?_⟩,h₁',h₂',h₃'⟩
  · intro i hi
    simp only [tag,mem_insert,mem_singleton] at hi
    omega
  · intro i hi
    change d i ≤ _
    simp only [tag,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> omega
  · intro x hx y hy i hi
    change Close (d i) _ _
    simp only [tag,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rw [h₁,deriv_B r hx,deriv_B r hy];exact g.B_close hσ hx hy
    · rw [h₂,deriv_old t hx,deriv_old t hy];exact t.slope_agree v.trail hx hy
    rw [h₃,deriv_old r hx,deriv_old r hy];exact r.slope_agree g.trail hx hy
  · simp only [tag,image_insert,image_singleton];rfl
  intro x hx y hy
  rw [h₂' _ (by simp [hx]),h₂' _ (by simp [hy])]
  exact cross_early v.trail v.disjoint hx hy

end Duo

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem projected_twins (hσ : Width r e σ X₀) (v : View r t) (hm : 4 ≤ m)
    (hp : ∃ i, t.γ (Y₀ i) ≠ t.γ (X₀ i)) :
    ∃ P Q, Twin (t.geo+1) X₀ Y₀ P Q (newColumn r e σ) ∧
      Twin (t.geo+1) X₀ Y₀ P Q (oldColumn t) ∧
      Twin (t.geo+1) X₀ Y₀ P Q (oldColumn r) := by
  obtain ⟨f,h',u,hp₀,hf,hh,hu⟩ := g.panel hσ v
  have h₁ (i) : (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0 := by
    rw [hf _ (g.left_all i),hf _ (g.right_all i),g.new_paired hσ]
  have h₂ : ∃ i, (h' (X₀ i)).coeff 0 ≠ (h' (Y₀ i)).coeff 0 := by
    obtain ⟨i,hi⟩ := hp
    refine ⟨i,fun he => hi (sub_eq_zero.mp ?_)⟩
    rw [hh _ (g.left_all i),hh _ (g.right_all i)] at he
    rw [← old_head v.trail (g.left_all i) (g.right_all i),he,sub_self]
  have h₃ : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0 := by
    obtain ⟨i,j,hij⟩ := g.new_varies hσ
    exact ⟨i,j,by rw [hf _ (g.left_all i),hf _ (g.left_all j)]; exact hij⟩
  obtain ⟨P,Q,hF,hH,hU⟩ := hp₀.lift g.toIndex hm h₁ h₂ h₃
  exact ⟨P,Q,hF.of_equal (fun _ => hf _ (g.left_all _)) (fun _ => hf _ (g.right_all _)),
    hH.of_equal (fun _ => hh _ (g.left_all _)) (fun _ => hh _ (g.right_all _)),
    hU.of_equal (fun _ => hu _ (g.left_all _)) (fun _ => hu _ (g.right_all _))⟩

end Duo

theorem unscale_pair {x x' y y' : Series}
    (hu : Close d x y) (hv : Close d x' y')
    (he : Close n (skipCost d x + skipCost d x') (skipCost d y + skipCost d y')) :
    Close (d+n) (x+x') (y+y') := by
  rw [Close,add_sub_add_comm,skip_sub hu,skip_sub hv,← mul_add,pow_add]
  rw [Close,add_sub_add_comm] at he
  exact mul_dvd_mul (dvd_refl _) he

theorem Twin.old (ix : Index (r.new e) l h X₀ Y₀)
    (tr : Trail q false t) (h₀ : Twin n X₀ Y₀ P Q (oldColumn t)) :
    Twin (t.geo+n) X₀ Y₀ P Q t.slope := by
  intro i j
  exact unscale_pair (t.slope_agree tr (ix.left_all _) (ix.right_all _))
    (t.slope_agree tr (ix.left_all _) (ix.right_all _)) (h₀ i j)

end StanleyM3.Disjoint
