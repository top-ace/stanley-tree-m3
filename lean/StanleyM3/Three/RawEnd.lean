module
public import StanleyM3.Three.Alignment

/-! The last moment argument for a disjoint segment in the original
variables, uniform for the first and all subsequent records. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} (p : Record q)

def portion (z : RTree) := tail p.raw (p.seg z).P
def base (z : RTree) := wt (p.seg z).P - X^p.raw * portion p z
def weighted (z : RTree) := C (p.α z) * wt (p.seg z).P

theorem portion_const (x : RTree) : (portion p x).coeff 0 = p.α x := by
  rw [portion,tail_coeff,Nat.add_zero]
  rfl

theorem base_unit (x : RTree) : (base p x).coeff 0 = 1 := by
  rw [base,coeff_sub,coeff_X_pow_mul',ite_eq_right (not_le.mpr p.raw_pos),sub_zero]
  exact P_zero _

theorem base_common (hx : x ∈ l+h) (hy : y ∈ l+h) : base p x = base p y := by
  ext i : 2
  rw [base,base,coeff_sub,coeff_sub,coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · next hi =>
    rw [portion,portion,tail_coeff,tail_coeff,Nat.add_sub_of_le hi]
    simp [layer]
  next hi =>
    rw [sub_zero,sub_zero]
    exact p.raw_agree hx hy i (lt_of_not_ge hi)

structure EndData (p : Record q) : Prop where
  paired : l.map p.α = h.map p.α
  zero : X^(p.d-p.raw) ∣ bracket l h (portion p)
  square : X^(p.d-p.raw) ∣ bracket l h (fun z => portion p z ^ 2)
  mixed : X^(p.d-p.raw) ∣ bracket l h (fun z => weighted p z * portion p z)
  last : X^(p.d-p.raw) ∣ bracket l h (fun z => weighted p z ^ 2)

namespace EndData
variable {p} (w : EndData p) (D : Deck 3 l h)
variable (ha : ∀ i, p.α (D.left i) = p.α (D.right i))

def pairSum (p : Record q) (D : Deck 3 l h) (i : Fin 3) :=
  portion p (D.left i) + portion p (D.right i)

def diff (p : Record q) (D : Deck 3 l h) (i : Fin 3) :=
  difference p.raw (p.seg (D.left i)) (p.seg (D.right i))

theorem diff_eq (p : Record q) (D : Deck 3 l h) (i : Fin 3) :
    diff p D i = portion p (D.left i) - portion p (D.right i) := rfl

include ha

theorem common_all (he : p.α (D.left 0) = p.α (D.left 2) ∧
    p.α (D.left 1) = p.α (D.left 2)) : False := by
  have hz (x) (hx : x ∈ l+h) : p.α x = p.α (D.left 2) := by
    have hl (i : Fin 3) : p.α (D.left i) = p.α (D.left 2) := by
      fin_cases i
      · exact he.1
      · exact he.2
      rfl
    obtain ⟨i,rfl⟩ := D.occurs hx
    cases i with
    | inl i => exact hl i
    | inr i => exact (ha i).symm.trans (hl i)
  exact p.raw_change (fun x hx y hy => (hz x hx).trans (hz y hy).symm)

theorem pairSum_const (i : Fin 3) : (pairSum p D i).coeff 0 = 2 * p.α (D.left i) := by
  rw [pairSum,coeff_add,portion_const,portion_const,ha,two_mul]

theorem mixed_eq (S : R[X]) (hp : ∀ z ∈ l+h, base p z = S) (i : Fin 3) :
    weighted p (D.left i) * portion p (D.left i) - weighted p (D.right i) * portion p (D.right i) =
    C (p.α (D.left i)) * (S+X^p.raw * pairSum p D i) * diff p D i := by
  have hv (z) (hz : z ∈ l+h) : weighted p z = C (p.α z)*(S+X^p.raw * portion p z) := by
    rw [weighted,← hp z hz,base,sub_add_cancel]
  rw [hv _ (Multiset.mem_add.mpr (.inl (D.left_mem i))),
    hv _ (Multiset.mem_add.mpr (.inr (D.right_mem i))),ha,diff_eq,pairSum]
  ring

theorem square_eq (S : R[X]) (hp : ∀ z ∈ l+h, base p z = S) (i : Fin 3) :
    weighted p (D.left i) ^ 2 - weighted p (D.right i) ^ 2 =
    C (p.α (D.left i))^2 * (2*S+X^p.raw * pairSum p D i) * (X^p.raw * diff p D i) := by
  have hv (z) (hz : z ∈ l+h) : weighted p z = C (p.α z)*(S+X^p.raw * portion p z) := by
    rw [weighted,← hp z hz,base,sub_add_cancel]
  rw [hv _ (Multiset.mem_add.mpr (.inl (D.left_mem i))),
    hv _ (Multiset.mem_add.mpr (.inr (D.right_mem i))),ha,diff_eq,pairSum]
  ring

include w

theorem system :
    System (p.d-p.raw) p.raw (base p (D.left 0))
      (p.α (D.left 0)) (p.α (D.left 1)) (p.α (D.left 2))
      (pairSum p D 0) (pairSum p D 1) (pairSum p D 2)
      (diff p D 0) (diff p D 1) (diff p D 2) := by
  have hp (z) (hz : z ∈ l+h) : base p z = base p (D.left 0) :=
    base_common p hz (Multiset.mem_add.mpr (.inl (D.left_mem 0)))
  refine ⟨p.raw_pos,base_unit _ _,pairSum_const D ha _,pairSum_const D ha _,pairSum_const D ha _,
    ?_,?_,?_,?_⟩
  · rw [← show bracket l h (portion p) = diff p D 0 + diff p D 1 + diff p D 2
      from bracket_three D _]
    exact w.zero
  · have hh := w.square
    rw [bracket_three D] at hh
    have he (i : Fin 3) : pairSum p D i * diff p D i =
        portion p (D.left i) ^ 2 - portion p (D.right i) ^ 2 := by
      rw [pairSum,diff_eq];ring
    rwa [he,he,he]
  · have hh := w.mixed
    rwa [bracket_three D,mixed_eq D ha _ hp,mixed_eq D ha _ hp,mixed_eq D ha _ hp] at hh
  have hh := w.last
  rwa [bracket_three D,square_eq D ha _ hp,square_eq D ha _ hp,square_eq D ha _ hp] at hh

omit ha in
theorem impossible (hd : p.disjoint) : False := by
  obtain ⟨D,ha⟩ := aligned q.lenL w.paired
  have hl (i) : D.left i ∈ l+h := Multiset.mem_add.mpr (.inl (D.left_mem i))
  have hr (i) : D.right i ∈ l+h := Multiset.mem_add.mpr (.inr (D.right_mem i))
  exact kernel_obstruction (common_all D ha)
    (hd _ (D.left_mem 0) _ (D.right_mem 0)) (hd _ (D.left_mem 1) _ (D.right_mem 1))
    (hd _ (D.left_mem 2) _ (D.right_mem 2))
    (p.order (hl _)) (p.order (hl _)) (p.order (hl _)) (p.order (hr _)) (p.order (hr _))
    (p.order (hr _)) (p.raw_agree (hl _) (hr _)) (p.raw_agree (hl _) (hr _))
    (p.raw_agree (hl _) (hr _)) (w.system D ha)

end EndData
end StanleyM3.Three

