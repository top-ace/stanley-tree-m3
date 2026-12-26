module
public import StanleyM3.Disjoint.Antipode

/-! A repeated node has only one slot to spare on any line through
that node. Two distinct incident lines exhaust the available directions
and a chord joining them supplies a third one. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
variable {L M N : V →ₗ[ℚ] V}

def fiber (A : Fin m → V) (x d : V) :=
  univ.filter (fun i => det d (A i) = det d x)

def Pole (A : Fin m → V) (D : Fin m → Fin m → V) :=
  ∀ d : V, d ≠ 0 → ∀ i j, A i ≠ A j → det d (A j-A i)=0 →
    (fiber A (A i) d).card ≤ count d (D i)+1

theorem fork (g : Deck A A D) (i : Fin m) :
    ∃ j k, A i ≠ A j ∧ A i ≠ A k ∧ det (D i j) (D i k) ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j, A i ≠ A j := by
    by_contra! h
    exact g.wide (1,0) (by simp) (det (1,0) (A i)) (fun j => by rw [h j])
      (fun j => by rw [h j])
  by_contra! hh
  have ht (k) : det (D i j) (A k) = det (D i j) (A i) := by
    by_cases he : A i=A k
    · rw [he]
    have h := hh j k hj he
    rwa [g.node i k he,det_sub,sub_eq_zero] at h
  exact g.wide (D i j) (g.nz i j) _ ht ht

theorem miss (g : Deck A A D) (h : Pole A D) (hj : A i ≠ A j)
    {p q : Fin m} (hp : A p=A i) (hq : A q=A i) (hpq : p ≠ q) :
    det (D i j) (D i p)=0 ∨ det (D i j) (D i q)=0 := by
  by_contra! hn
  let d := D i j
  let t := univ.filter (fun z => det d (D i z)=0)
  have hc : (fiber A (A i) d).card ≤ t.card + 1 :=
    h d (g.nz i j) i j hj (by rw [← g.node i j hj,det_self])
  have hs : insert p (insert q t) ⊆ fiber A (A i) d := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hz with rfl|hz
    · rw [hp]
    rcases mem_insert.mp hz with rfl|hz
    · rw [hq]
    exact (g.movement (g.nz i j) (mem_filter.mp hz).2).symm
  have hh := card_le_card hs
  have h₁ : p ∉ t := fun h => hn.1 (mem_filter.mp h).2
  have h₂ : q ∉ t := fun h => hn.2 (mem_filter.mp h).2
  rw [card_insert_of_notMem (by simp [hpq,h₁]),card_insert_of_notMem h₂] at hh
  omega

theorem join_ne (g : Deck A A D) (hj : A i ≠ A j) (hk : A i ≠ A k)
    (he : det (D i j) (D i k) ≠ 0) :
    det (D i j) (D j k) ≠ 0 ∧ det (D i k) (D j k) ≠ 0 := by
  have hn : A j ≠ A k := by
    intro h
    exact he (by rw [g.node _ _ hj,g.node _ _ hk,h,det_self])
  have hh : D j k = D i k - D i j := by
    rw [g.node _ _ hn,g.node _ _ hk,g.node _ _ hj,sub_sub_sub_cancel_right]
  rw [hh,det_sub,det_sub,det_self,det_self,sub_zero,zero_sub,neg_ne_zero]
  exact ⟨he,mt det_flip.mp he⟩

theorem matched_injective (g : Deck A A D) (h : Pole A D) : Function.Injective A := by
  intro p q hpq
  by_contra hn
  obtain ⟨j,k,hj,hk,he⟩ := fork g p
  obtain ⟨u,hu⟩ := g.direction j k p
  obtain ⟨hj',hk'⟩ := join_ne g hj hk he
  have ne (l : Fin m) (hl : det (D p l) (D j k) ≠ 0) : det (D p l) (D p u) ≠ 0 :=
    fun e => hl (trans (g.nz p u) (det_flip.mp e) (det_flip.mp hu))
  have line (u : Fin m) (hu : A p ≠ A u) :
      det (D p u) (D p p)=0 ∨ det (D p u) (D p q)=0 :=
    miss g h hu rfl hpq.symm hn
  have ht : A p = A u := by
    by_contra hv
    rcases line u hv with h₁|h₁ <;> rcases line j hj with h₂|h₂ <;> rcases line k hk with h₃|h₃
    all_goals first
      | exact ne _ hj' (trans (g.nz _ _) (det_flip.mp h₂) (det_flip.mp h₁))
      | exact ne _ hk' (trans (g.nz _ _) (det_flip.mp h₃) (det_flip.mp h₁))
      | exact he (trans (g.nz _ _) (det_flip.mp h₂) (det_flip.mp h₃))
  obtain ⟨z,hz,huz⟩ : ∃ z, A z=A p ∧ u ≠ z := by
    by_cases hu : u=p
    · exact ⟨q,hpq.symm,hu ▸ hn⟩
    exact ⟨p,rfl,hu⟩
  have h₁ := (miss g h hj ht.symm hz huz).resolve_left (ne _ hj')
  have h₂ := (miss g h hk ht.symm hz huz).resolve_left (ne _ hk')
  exact he (trans (g.nz _ _) (det_flip.mp h₁) (det_flip.mp h₂))

end StanleyM3.Disjoint.Plot
