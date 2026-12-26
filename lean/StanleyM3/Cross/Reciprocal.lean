module
public import StanleyM3.Cross.Counts

/-! At the largest contact there is a vertex with nonzero sum of reciprocal
differences. Pairing the two orientations avoids any order on the function field. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

abbrev FieldR := FractionRing R
abbrev liftR := algebraMap R FieldR

theorem lift_inj : Function.Injective liftR := IsFractionRing.injective _ _

theorem lift_ne (hn : A ≠ 0) : liftR A ≠ 0 := (map_ne_zero_iff liftR lift_inj).mpr hn

open Finset

theorem nonzero_reciprocal {α K : Type} [Field K] [CharZero K] (s : Multiset α)
    (D : α → α → Prop) [DecidableRel D] (g : α → K) (hs : ∀ x y, D x y → D y x)
    (hn : ∀ x ∈ s, ∀ y ∈ s, D x y → g y ≠ g x)
    (he : ∃ x ∈ s, ∃ y ∈ s, D x y) :
    ∃ x ∈ s, (s.map fun y => if D x y then (g y-g x)⁻¹ else 0).sum ≠ 0 := by
  by_contra! hh
  let I := Fin s.toList.length
  let f : I → α := s.toList.get
  have hf : univ.val.map f = s := by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  have hm (i : I) : f i ∈ s := by
    rw [← hf]
    exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))
  let E : Finset (I × I) := univ.filter (fun z => D (f z.1) (f z.2))
  have hp : 0 < E.card := by
    obtain ⟨x,hx,y,hy,hd⟩ := he
    rw [← hf] at hx hy
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hy
    exact card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  let b (i j : I) := if D (f i) (f j) then -g (f i)*(g (f j)-g (f i))⁻¹ else 0
  have hz : ∑ i : I, ∑ j : I, b i j = 0 := by
    apply sum_eq_zero
    intro i _
    have hc := hh _ (hm i)
    rw [← hf,Multiset.map_map] at hc
    change (∑ j : I, if D (f i) (f j) then (g (f j)-g (f i))⁻¹ else 0) = 0 at hc
    rw [show (∑ j : I, b i j) = -g (f i) *
      (∑ j : I, if D (f i) (f j) then (g (f j)-g (f i))⁻¹ else 0) by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [b,mul_ite],hc,mul_zero]
  have ho (i j : I) : b i j + b j i = if D (f i) (f j) then (1:K) else 0 := by
    by_cases hd : D (f i) (f j)
    · unfold b
      rw [ite_eq_left hd,ite_eq_left hd,ite_eq_left (hs _ _ hd),
        ← neg_sub (g (f j)),inv_neg]
      have he := mul_inv_cancel₀ (sub_ne_zero.mpr (hn _ (hm i) _ (hm j) hd))
      linear_combination he
    simp [b,hd,mt (hs (f j) (f i)) hd]
  apply (Nat.cast_ne_zero (R:=K)).mpr hp.ne'
  calc
    (E.card : K) = ∑ _ ∈ E, (1:K) := by simp
    _ = ∑ i : I, ∑ j : I, (b i j + b j i) := by
      unfold E
      rw [sum_filter,Fintype.sum_prod_type]
      simp_rw [ho]
    _ = 0 := by simp only [sum_add_distrib,hz,zero_add]; rw [sum_comm,hz]


def invSum {α : Type} (s : Multiset α) (d : α → ℕ) (g : α → R) (n : ℕ) : FieldR :=
  (s.map fun y => if d y = n then (liftR (g y))⁻¹ else 0).sum

def outer (h : Multiset RTree) (k : ℕ) (x : RTree) := h.filter (fun y => kind k y ≠ kind k x)
def inner (h : Multiset RTree) (k : ℕ) (x : RTree) := h.filter (fun y => kind k y = kind k x)

theorem outer_add (h : Multiset RTree) (k : ℕ) (x : RTree) : outer h k x + inner h k x = h := by
  rw [add_comm]
  exact Multiset.filter_add_not _ _

theorem invSum_outer (h : Multiset RTree) (k n : ℕ) (x : RTree) :
    invSum (outer h k x) (contact k x) (principal k x) n =
      (h.map fun y => if kind k y ≠ kind k x ∧ contact k x y = n then
        (liftR (gamma k n y)-liftR (gamma k n x))⁻¹ else 0).sum := by
  induction h using Multiset.induction_on with
  | empty => simp [invSum,outer]
  | @cons y t ih =>
    unfold invSum outer at *
    by_cases he : kind k y = kind k x
    · simp [he,ih]
    rw [Multiset.filter_cons_of_pos (p:=fun y => kind k y ≠ kind k x) _ he,Multiset.map_cons,Multiset.map_cons,
      Multiset.sum_cons,Multiset.sum_cons,ih]
    by_cases h : contact k x y = n
    · rw [ite_eq_left h,ite_eq_left (And.intro he h),principal,ite_eq_right he,h,map_sub]
    rw [ite_eq_right h,ite_eq_right (fun e => h e.2)]

theorem critical (hv : ¬Common h (kind k)) :
    ∃ n, 0 < n ∧ (∀ x ∈ h, ∀ y ∈ h, kind k y ≠ kind k x → contact k x y ≤ n) ∧
      ∃ x ∈ h, invSum (outer h k x) (contact k x) (principal k x) n ≠ 0 := by
  let E := (h.toFinset ×ˢ h.toFinset).filter (fun z => kind k z.2 ≠ kind k z.1)
  have hm (x y) : (x,y) ∈ E ↔ x ∈ h ∧ y ∈ h ∧ kind k y ≠ kind k x := by
    simp [E,and_assoc]
  have he : E.Nonempty := by
    unfold Common at hv
    push Not at hv
    obtain ⟨x,hx,y,hy,hn⟩ := hv
    exact ⟨(y,x),(hm ..).mpr ⟨hy,hx,hn⟩⟩
  obtain ⟨⟨x,y⟩,ht,ht'⟩ := exists_max_image E (fun z => contact k z.1 z.2) he
  obtain ⟨hx,hy,hn⟩ := (hm x y).mp ht
  let n := contact k x y
  refine ⟨n,contact_pos hn,fun u hu v hv he =>
    ht' (u,v) ((hm ..).mpr ⟨hu,hv,he⟩),?_⟩
  simp_rw [invSum_outer]
  refine nonzero_reciprocal h (fun i j => kind k j ≠ kind k i ∧ contact k i j = n)
    (fun i => liftR (gamma k n i)) ?_ ?_ ⟨x,hx,y,hy,hn,rfl⟩
  · exact fun i j hd => ⟨Ne.symm hd.1,(contact_symm k j i).trans hd.2⟩
  intro i _ j _ hd
  apply lift_inj.ne
  rw [← hd.2]
  exact sub_ne_zero.mp (gamma_ne hd.1)

end StanleyM3.Cross
