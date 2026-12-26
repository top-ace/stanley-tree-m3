module
public import StanleyM3.Disjoint.Transfer

/-! Three marked columns: a new one and two earlier ones. The two
earlier marks may coincide. Contact costs are read after a faithful
rational specialization of the three columns. -/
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
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ} {f g h₀ : RTree → Series} {u₀ v₀ : ℚ}
variable {α : Type} {label : RTree → α}

theorem Plot.wide_of_vertical {A B : Fin m → Plot.V}
    (hh : ∃ i, (A i).1=(B i).1 ∧ A i ≠ B i)
    (hv : ∃ i j, (A i).1 ≠ (A j).1) : Plot.Wide A B := by
  obtain ⟨i,hi,hn⟩ := hh
  obtain ⟨u,v,h⟩ := hv
  intro d hd c hl hr
  have he (i j) := (hl i).trans (hr j).symm
  have hy : (A i).2 ≠ (B i).2 := fun he => hn (Prod.ext hi he)
  have hd₁ : d.1=0 := by
    have ht := he i i
    rw [Plot.det,Plot.det,hi,sub_left_inj,← sub_eq_zero,← mul_sub] at ht
    exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hy)
  have ht := (hl u).trans (hl v).symm
  rw [Plot.det,Plot.det,hd₁,zero_mul,zero_mul,sub_right_inj,← sub_eq_zero,← mul_sub] at ht
  exact hd (Prod.ext hd₁ ((mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr h)))

theorem Accurate.wide (ha : Accurate (l+h) k f g h₀ u₀ v₀) (hk : 0<k)
    (ix : Index label l h X₀ Y₀)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0) :
    Plot.Wide (Plot.ground (spot f g h₀ u₀ v₀ ∘ X₀))
      (Plot.ground (spot f g h₀ u₀ v₀ ∘ Y₀)) := by
  apply Plot.wide_of_vertical
  · obtain ⟨i,hi⟩ := hg
    refine ⟨i,?_,fun h => hi (congrArg (fun p => p.2.1)
      (ha.pair (ix.left_all i) (ix.right_all i) hk h))⟩
    simp only [Plot.ground,Function.comp_apply,spot_coeff,readAtom,atom,hf]
  obtain ⟨i,j,hij⟩ := hv
  exact ⟨i,j,fun h => hij (ha.first (ix.left_all i) (ix.left_all j) hk h)⟩

theorem Accurate.contact (ha : Accurate (l+h) k f g h₀ u₀ v₀)
    (hb : 0 < b) (hb' : b ≤ k) (hx : x ∈ l) (hy : y ∈ h)
    (hh : ¬ Close (k-b+1) (g x) (g y)) :
    ∃ n, b+n ≤ k ∧ Plot.Contact n (spot f g h₀ u₀ v₀ x) (spot f g h₀ u₀ v₀ y) := by
  have hn : ¬ Plot.Near (k-b+1) (spot f g h₀ u₀ v₀ x) (spot f g h₀ u₀ v₀ y) :=
    fun h => hh (ha.near (by simp [hx]) (by simp [hy]) (by omega) h).2.1
  unfold Plot.Near at hn
  push Not at hn
  obtain ⟨ht,he⟩ := Nat.find_spec hn
  exact ⟨Nat.find hn,by omega,fun i hi => by_contra
    (fun h => Nat.find_min hn hi ⟨by omega,h⟩),he⟩

theorem skip_back (h : Close d F G) (he : Close n (skipCost d F) (skipCost d G)) :
    Close (d+n) F G := by
  rw [Close,pow_add,skip_sub h]
  exact mul_dvd_mul (dvd_refl _) he

structure Panel (q : Alpha a m s c k l h u v) (b : ℕ) (S : Finset ℕ)
    (D : ℕ → ℕ) (f g h₀ : RTree → Series) : Prop where
  pos : 0 < b
  small : b ≤ k
  exclusive : Exclusive a S
  bound : ∀ i ∈ S, D i ≤ b
  common : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, Close (D i) (deriv i x) (deriv i y)
  columns : S.image (geoB D) = {f,g,h₀}
  early : ∀ x ∈ l, ∀ y ∈ h, ¬Close (k-b+1) (g x) (g y)

namespace Panel
variable (p : Panel q b S D f g h₀)
include p

theorem gen (F : RTree → Series) (hf : F ∈ ({f,g,h₀} : Finset (RTree → Series))) :
    Generated (l+h) (geoA b) S (geoB D) F := by
  rw [← p.columns] at hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  exact Generated.slope _ hi

theorem row (ha : Accurate (l+h) k f g h₀ u₀ v₀) (hx : x ∈ l) (hy : y ∈ h)
    (hn : b+n ≤ k) (he : Plot.Contact n (spot f g h₀ u₀ v₀ x) (spot f g h₀ u₀ v₀ y)) :
    ∀ i ∈ S, Close (D i+n) (deriv i y) (deriv i x) := by
  intro i hi
  have h₁ : x ∈ l+h := by simp [hx]
  have h₂ : y ∈ l+h := by simp [hy]
  obtain ⟨hf,hg,hh⟩ := ha.near h₁ h₂ (by omega) he.low
  apply Close.symm
  apply skip_back (p.common _ h₁ _ h₂ _ hi)
  change Close n (geoB D i x) (geoB D i y)
  have ht := mem_image_of_mem (geoB D) hi
  rw [p.columns] at ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with h|h|h <;> rw [h] <;> assumption

end Panel

def Twin (n : ℕ) (X₀ Y₀ : Fin m → RTree) (p q : Fin m → Fin m) (F : RTree → Series) :=
  ∀ i j, Close n (F (X₀ i)+F (X₀ (p i))) (F (Y₀ j)+F (Y₀ (q j)))

theorem Panel.projection (p : Panel q b S D f g h₀)
    (ha : Accurate (l+h) k f g h₀ u₀ v₀) (ix : Index label l h X₀ Y₀) (hm : 4≤m)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0) :
    Plot.Diam b (spot f g h₀ u₀ v₀ ∘ X₀) (spot f g h₀ u₀ v₀ ∘ Y₀) := by
  choose! δ hδ hc using fun x hx y hy =>
    ha.contact p.pos p.small hx hy (p.early x hx y hy)
  let z : Fin m := ⟨0,by omega⟩
  let w := (h.map (δ (X₀ z))).sum
  have he := geo_gain (η := δ (X₀ z)) q p.small p.exclusive p.bound p.common (ix.mem_left z)
    (fun y hy => ⟨hδ _ (ix.mem_left z) _ hy,
      p.row ha (ix.mem_left z) hy (hδ _ (ix.mem_left z) _ hy) (hc _ (ix.mem_left z) _ hy)⟩)
  obtain ⟨h₁,h₂⟩ := tests ix.left ix.right he (p.gen f (by simp)) (p.gen g (by simp))
    (p.gen h₀ (by simp)) u₀ v₀
  have H : Plot.Frame m (w+b) w (spot f g h₀ u₀ v₀ ∘ X₀) (spot f g h₀ u₀ v₀ ∘ Y₀)
      (fun i j => δ (X₀ i) (Y₀ j)) :=
    ⟨hm,ha.wide q.positive ix hf hg hv,fun i j => hc _ (ix.mem_left i) _ (ix.mem_right j),
      Nat.lt_add_of_pos_right p.pos,⟨z,(listed_sum ix.right _).symm⟩,h₁,h₂⟩
  exact H.directionslift rfl

/-- The third coordinate is read by a single faithful perturbation
of the second. The same opposite index functions serve all columns. -/
theorem Panel.lift (p : Panel q b S D f g h₀) (ix : Index label l h X₀ Y₀) (hm : 4≤m)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0) :
    ∃ p q, Twin b X₀ Y₀ p q f ∧ Twin b X₀ Y₀ p q g ∧ Twin b X₀ Y₀ p q h₀ := by
  obtain ⟨_,_,ha⟩ := accurate (l+h) k f g h₀
  obtain ⟨P,Q,hq⟩ := p.projection ha ix hm hf hg hv
  have he i j := ha.four (ix.left_all i) (ix.left_all (P i)) (ix.right_all j)
    (ix.right_all (Q j)) p.small (hq i j)
  exact ⟨P,Q,fun i j => (he i j).1,fun i j => (he i j).2.1,fun i j => (he i j).2.2⟩

end StanleyM3.Disjoint
