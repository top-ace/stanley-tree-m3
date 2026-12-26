module
public import StanleyM3.Polygon.Duo

/-! The old mark and the optional third mark may be any two marked
variables. Their positions need not be records. The first differing
orders fix the normalization even if two indices coincide. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
open StanleyM3.Disjoint Polynomial
variable {a m s c k n b : ℕ} {l h u v : Multiset RTree} {q : Alpha a m s c k l h u v}
variable {X₀ Y₀ : Fin m → RTree} {S : Finset ℕ} {D : ℕ → ℕ}
variable {f g h₀ : RTree → Series} {u₀ v₀ : ℚ} {α : Type} {label : RTree → α}
variable {σ τ : Shape} {π ρ : Fin σ.size ≃ Fin m} {π' ρ' : Fin τ.size ≃ Fin m}
variable {r t : Record q} {e w d : ℕ} {p₀ : Fin m → ℕ}
variable {i j p : ℕ} {M : Multiset RTree}
open Obstruction (skipCost skipCost_coeff)

def normalizedColumn (i d : ℕ) (x : RTree) := skipCost d (deriv i x)

structure Variation (M : Multiset RTree) (i d : ℕ) : Prop where
  common : ∀ x ∈ M, ∀ y ∈ M, Close d (deriv i x) (deriv i y)
  hit : ∃ x ∈ M, ∃ y ∈ M, (deriv i x).coeff d ≠ (deriv i y).coeff d

theorem Variation.minimal (hi : Variation M i d) (hj : Variation M i n) : n ≤ d := by
  obtain ⟨x,hx,y,hy,he⟩ := hi.hit
  exact le_of_not_gt fun ht => he ((hj.common x hx y hy).coeff ht)

theorem Variation.unique (hi : Variation M i d) (hj : Variation M i n) : d = n :=
  le_antisymm (hj.minimal hi) (hi.minimal hj)

theorem Variation.new (z : Duo r e w X₀ Y₀ p₀) (hd : Width r e d X₀) :
    Variation (l+h) (a-(r.b+e)) d := by
  constructor
  · intro x hx y hy
    rw [deriv_B r hx,deriv_B r hy]
    exact z.B_close hd hx hy
  obtain ⟨i,j,hh⟩ := z.new_varies hd
  refine ⟨_,z.left_all i,_,z.left_all j,?_⟩
  rw [deriv_B r (z.left_all i),deriv_B r (z.left_all j)]
  simpa only [newColumn,skipCost_coeff,add_zero] using hh

def rates (p i d b n : ℕ) (j : ℕ) := if j=p then d else if j=i then b else n

theorem Variation.columns (hp : Variation (l+h) p d) (hi : Variation (l+h) i b)
    (hj : Variation (l+h) j n) (q : Alpha a m s c k l h u v)
    (hd : d ≤ b) (hn : n ≤ b) (hb : b+1 ≤ k)
    (hl : LinearMarks (l+h) {p,i,j})
    (he : ∀ x ∈ l, ∀ y ∈ h, ¬Close (k-1) (deriv i x) (deriv i y)) :
    Columns q (b+1) {p,i,j} (rates p i d b n) (normalizedColumn p d)
      (normalizedColumn i b) (normalizedColumn j n) := by
  let D := rates p i d b n
  have ep : D p=d := by simp [D,rates]
  have ei : D i=b := by
    by_cases h : i=p
    · subst i; exact ep.trans (hp.unique hi)
    simp [D,rates,h]
  have ej : D j=n := by
    by_cases h : j=p
    · subst j; exact ep.trans (hp.unique hj)
    by_cases h' : j=i
    · subst j; exact ei.trans (hi.unique hj)
    simp [D,rates,h,h']
  refine ⟨Nat.succ_pos _,hb,hl,?_,?_,?_,?_⟩
  · intro t ht
    change D t ≤ _
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> omega
  · intro x hx y hy t ht
    change Close (D t) _ _
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · rw [ep]; exact hp.common x hx y hy
    · rw [ei]; exact hi.common x hx y hy
    rw [ej]; exact hj.common x hx y hy
  · have ha (t) : geoB D t = normalizedColumn t (D t) := rfl
    rw [image_insert,image_insert,image_singleton,ha,ha,ha,ep,ei,ej]
  intro x hx y hy hh
  exact he x hx y hy ((skip_back (hi.common x (by simp [hx]) y (by simp [hy])) hh).mono
    (by omega))

/-- Lemma directionslift with arbitrary mutually exclusive old and
third marks. The old cross condition says that each difference has a
nonzero coefficient of degree at most k−2. To use only two columns,
repeat the old mark in the third slot. -/
theorem duo_marks (z : Duo r e w X₀ Y₀ p₀) (hd : Width r e d X₀)
    (hm : 4 ≤ m) (hi : Variation (l+h) i b) (hj : Variation (l+h) j n)
    (hb : d < b) (hn : n ≤ b)
    (hl : LinearMarks (l+h) {a-(r.b+e),i,j})
    (he : ∀ x ∈ l, ∀ y ∈ h, ¬Close (k-1) (deriv i x) (deriv i y))
    (hp : ∃ t, (deriv i (X₀ t)).coeff b ≠ (deriv i (Y₀ t)).coeff b) :
    (m=4 ∨ m=6) ∧ ∃ σ π ρ, Lifted (b+1) X₀ Y₀
      (newColumn r e d) (normalizedColumn i b) (normalizedColumn j n) σ π ρ := by
  have hk : b+1 ≤ k := by
    let t : Fin m := ⟨0,by omega⟩
    have ht := he _ (z.mem_left t) _ (z.mem_right t)
    by_contra! bad
    exact ht ((hi.common _ (z.left_all t) _ (z.right_all t)).mono (by omega))
  have hc := (Variation.new z hd).columns hi hj q hb.le hn hk hl he
  have hh (x) (hx : x ∈ l+h) : normalizedColumn (a-(r.b+e)) d x = newColumn r e d x := by
    rw [normalizedColumn,deriv_B r hx]
  have h₁ (t) : (normalizedColumn (a-(r.b+e)) d (X₀ t)).coeff 0 =
      (normalizedColumn (a-(r.b+e)) d (Y₀ t)).coeff 0 := by
    rw [hh _ (z.left_all t),hh _ (z.right_all t),z.new_paired hd]
  have h₂ : ∃ t, (normalizedColumn i b (X₀ t)).coeff 0 ≠
      (normalizedColumn i b (Y₀ t)).coeff 0 := by
    simpa only [normalizedColumn,skipCost_coeff,add_zero] using hp
  have h₃ : ∃ t t', (normalizedColumn (a-(r.b+e)) d (X₀ t)).coeff 0 ≠
      (normalizedColumn (a-(r.b+e)) d (X₀ t')).coeff 0 := by
    obtain ⟨t,t',ht⟩ := z.new_varies hd
    exact ⟨t,t',by rw [hh _ (z.left_all t),hh _ (z.left_all t')];exact ht⟩
  obtain ⟨h₄,σ,π,ρ,h₅⟩ := directionslift_exact hc z.toIndex hm h₁ h₂ h₃
  exact ⟨h₄,σ,π,ρ,h₅.congr z.toIndex hh (fun _ _ => rfl) (fun _ _ => rfl)⟩

end StanleyM3.Polygon
