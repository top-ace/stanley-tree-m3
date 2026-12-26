module
public import StanleyM3.Disjoint.Separated

/-! Secant or tangent lines in general position. A slot consists of
a plus point, a minus point and their first nonzero difference. -/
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

structure Config (A B : Fin m → V) (D : Fin m → Fin m → V) (a : ℚ) : Prop
    extends Deck A B D where
  clean : Clean D
  gap : ∀ i, B i = A i + a • D i i
  off : ∀ i j, i ≠ j → A i ≠ B j
  moments : Jet A B (fun i => D i i)

def axis (A : Fin m → V) (D : Fin m → Fin m → V) (i j : Fin m) := line (A i) (D i j)

def pairLines (A : Fin m → V) (D : Fin m → Fin m → V) (i j : Fin m) :=
  [axis A D i i,axis A D j j]

def crossLines (A : Fin m → V) (D : Fin m → Fin m → V) (i j : Fin m) :=
  [axis A D i j,axis A D j i]

def faceLines (A : Fin m → V) (D : Fin m → Fin m → V) (s : Finset (Fin m)) :=
  s.toList.map fun i => axis A D i i

namespace Config
variable (g : Config A B D a)
include g

theorem col (i j k : Fin m) (hjk : j ≠ k) : det (D j i) (D k i) ≠ 0 := by
  simpa [rev] using g.clean_swap g.clean i j k hjk

theorem left_injective : Function.Injective A := by
  intro i j he
  by_contra hn
  obtain ⟨k,hk,hk'⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
    have hm := g.size
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (univ \ ({i,j} : Finset (Fin m))).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      have := card_insert_le i ({j} : Finset (Fin m))
      rw [card_singleton] at this
      omega)
    exact ⟨k,fun e => (mem_sdiff.mp hk).2 (by simp [e]),fun e => (mem_sdiff.mp hk).2 (by simp [e])⟩
  apply g.col k i j hn
  rw [g.node i k (g.off i k hk),g.node j k (g.off j k hk'),he,det_self]

theorem edge (i j : Fin m) : det (D i j) (B j-A i) = 0 := by
  by_cases h : A i=B j
  · rw [h,sub_self,det_zero]
  rw [g.node i j h,det_self]

theorem collinear_iff (i j : Fin m) (h : i ≠ j) (d : V) :
    det d (D i j) = 0 ↔ det d (B j-A i)=0 := by rw [g.node i j (g.off i j h)]

theorem axis_left (i j k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) :
    val (axis A D i j) (A k) ≠ 0 := by
  rw [axis,val_line]
  intro hv
  apply g.col j i k hki.symm
  have he := g.edge i j
  rw [g.node k j (g.off _ _ hkj),det_sub]
  rw [det_sub] at hv he
  exact sub_eq_zero.mpr ((sub_eq_zero.mp he).trans (sub_eq_zero.mp hv).symm)

theorem axis_right (i j k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) :
    val (axis A D i j) (B k) ≠ 0 := by
  rw [axis,val_line]
  exact (g.collinear_iff i k hki.symm (D i j)).not.mp (g.clean _ _ _ hkj.symm)

theorem axis_vanish (i : Fin m) : Vanish (A i) (B i) (D i i) [axis A D i i] := by
  exact vanishes (F := axis A D i i) (by simp [axis,val_line]) (by rw [axis,val_line,g.edge])
    (by simp [axis,line]) (by simp)

theorem face_ne (s : Finset (Fin m)) (hi : i ∉ s) :
    out (faceLines A D s) (A i) ≠ 0 ∧ out (faceLines A D s) (B i) ≠ 0 := by
  constructor
  · apply out_ne
    intro F hF
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hF
    exact g.axis_left j j i (by rintro rfl; exact hi (mem_toList.mp hj)) (by rintro rfl; exact hi (mem_toList.mp hj))
  apply out_ne
  intro F hF
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hF
  exact g.axis_right j j i (by rintro rfl; exact hi (mem_toList.mp hj)) (by rintro rfl; exact hi (mem_toList.mp hj))

theorem face_vanish (s : Finset (Fin m)) (hi : i ∈ s) :
    Vanish (A i) (B i) (D i i) (faceLines A D s) := by
  apply vanishes (F := axis A D i i)
  · simp [axis,val_line]
  · rw [axis,val_line,g.edge]
  · simp [axis,line]
  exact List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩

end Config

theorem vanish_pair (F G : Form) (gap : y=x+a • u)
    (hx : val F x=0) (hy : val G y=0) :
    Vanish x y u [F,G] ∧ Vanish x y u [G,F] := by
  have hf : val F y = a * det F.dir u := by rw [gap,val_add,hx,zero_add]
  have hg : val G x = -(a * det G.dir u) := by rw [gap,val_add] at hy; exact eq_neg_of_add_eq_zero_left hy
  constructor <;> simp [Vanish,shift,hx,hy,hf,hg]
  ring

namespace Config
variable (g : Config A B D a)
include g

theorem bases (i j : Fin m) :
    Vanish (A i) (B i) (D i i) (pairLines A D i j) ∧
    Vanish (A j) (B j) (D j j) (pairLines A D i j) ∧
    Vanish (A i) (B i) (D i i) (crossLines A D i j) ∧
    Vanish (A j) (B j) (D j j) (crossLines A D i j) :=
  ⟨(g.axis_vanish i).append [axis A D j j],(g.axis_vanish j).insert _,
    (vanish_pair (axis A D i j) (axis A D j i) (g.gap i)
      (by simp [axis,val_line]) (by rw [axis,val_line,g.edge])).1,
    (vanish_pair (axis A D j i) (axis A D i j) (g.gap j)
      (by simp [axis,val_line]) (by rw [axis,val_line,g.edge])).2⟩

theorem bases_nonzero (i j k : Fin m) (hi : k ≠ i) (hj : k ≠ j) :
    out (pairLines A D i j) (A k) ≠ 0 ∧ out (crossLines A D i j) (A k) ≠ 0 := by
  simp only [pairLines,crossLines,out_cons,out_nil,mul_one]
  exact ⟨mul_ne_zero (g.axis_left i i k hi hi) (g.axis_left j j k hj hj),
    mul_ne_zero (g.axis_left i j k hi hj) (g.axis_left j i k hj hi)⟩

end Config

end StanleyM3.Disjoint.Plot
