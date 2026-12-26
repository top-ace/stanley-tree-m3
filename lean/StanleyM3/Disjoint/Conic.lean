module
public import StanleyM3.Disjoint.Config

/-! A conic through the paired slots. Two slots supply four incidence
conditions. One more point fixes the pencil. Products of the other
slot lines isolate its derivative, and then both conditions at every
remaining slot by affine tests. -/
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

structure Pencil where
  F : Form
  G : Form
  H : Form
  J : Form
  q : ℚ

namespace Pencil
variable (P : Pencil)

def eval (x : V) := out [P.F,P.G] x - P.q * out [P.H,P.J] x
def dif (x y u : V) := shift x y u [P.F,P.G] - P.q * shift x y u [P.H,P.J]
def on (x y u : V) := P.eval x = 0 ∧ P.dif x y u = 0

theorem via (hf : Vanish x y u [P.F,P.G]) (hg : Vanish x y u [P.H,P.J]) :
    P.on x y u := by simp [on,eval,dif,hf.1,hg.1,hf.2.2,hg.2.2]

theorem trial (h : Jet A B U) (ht : 2+t.length < m)
    (ho : ∀ j, j ≠ i → P.on (A j) (B j) (U j) ∨ Vanish (A j) (B j) (U j) t) :
    P.dif (A i) (B i) (U i)*out t (B i) + P.eval (A i)*shift (A i) (B i) (U i) t = 0 := by
  have he (s : List Form) (hs : s.length=2) :
      ∑ j, (shift (A j) (B j) (U j) s * out t (B j) +
        out s (A j)*shift (A j) (B j) (U j) t) = 0 := by
    simpa only [shift_append] using h (s++t) (by rw [List.length_append,hs];exact ht)
  have hh : ∑ j, (P.dif (A j) (B j) (U j)*out t (B j) +
      P.eval (A j)*shift (A j) (B j) (U j) t) = 0 := by
    have he' := congrArg (fun a => a - P.q * ∑ j, (shift (A j) (B j) (U j) [P.H,P.J] *
      out t (B j) + out [P.H,P.J] (A j)*shift (A j) (B j) (U j) t)) (he [P.F,P.G] rfl)
    change _ = 0 - P.q * _ at he'
    conv_rhs at he' => rw [he _ rfl,mul_zero,sub_zero]
    rw [mul_sum,← sum_sub_distrib] at he'
    rw [← he']
    exact sum_congr rfl fun j _ => by unfold dif eval;ring
  rw [sum_eq_single_of_mem i (mem_univ i)] at hh
  · exact hh
  intro j _ hji
  rcases ho j hji with h'|h'
  · rw [h'.1,h'.2,zero_mul,zero_mul,zero_add]
  rw [h'.2.2,h'.2.1,mul_zero,mul_zero,zero_add]

theorem derive (h : Jet A B U) (ht : 2+t.length < m)
    (ho : ∀ j, j ≠ i → P.on (A j) (B j) (U j) ∨ Vanish (A j) (B j) (U j) t)
    (hn : out t (B i) ≠ 0) (he : P.eval (A i) = 0) :
    P.on (A i) (B i) (U i) := by
  have hh := P.trial h ht ho
  rw [he,zero_mul,add_zero] at hh
  exact ⟨he,(mul_eq_zero.mp hh).resolve_right hn⟩

theorem determine (h : Jet A B U) (ht : 3+t.length < m)
    (ho : ∀ j, j ≠ i → P.on (A j) (B j) (U j) ∨ Vanish (A j) (B j) (U j) t)
    (hn : out t (B i) ≠ 0) (hn' : out t (A i) ≠ 0) (hu : U i ≠ 0) :
    P.on (A i) (B i) (U i) := by
  let L := line (B i) ((U i).2,-(U i).1)
  have he : val L (B i) = 0 := by simp [L,val_line]
  have hd : det L.dir (U i) ≠ 0 := by
    have hv : det L.dir (U i) = dot (U i) (U i) := by simp [det,dot,L,line];ring
    rw [hv];exact (dot_pos hu).ne'
  have hh := P.trial h (t := t++[L]) (by simp;omega) (i := i) (fun j hj =>
    (ho j hj).imp_right (fun hv => hv.append _))
  simp only [out_append,shift_append,out_cons,he,shift,out_nil,mul_zero,
    add_zero,mul_one,zero_add] at hh
  exact P.derive h (by omega) ho hn ((mul_eq_zero.mp hh).resolve_right (mul_ne_zero hn' hd))

end Pencil

def design (A : Fin m → V) (D : Fin m → Fin m → V) (i j : Fin m) (q : ℚ) : Pencil :=
  ⟨axis A D i i,axis A D j j,axis A D i j,axis A D j i,q⟩


theorem third (hm : 4 ≤ m) (i j : Fin m) : ∃ k, k ≠ i ∧ k ≠ j := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (univ \ ({i,j} : Finset (Fin m))).card by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := card_insert_le i ({j} : Finset (Fin m))
    rw [card_singleton] at this
    omega)
  refine ⟨k,?_⟩
  simpa using hk

namespace Config
variable (g : Config A B D a)
include g

theorem conic (hij : i ≠ j) : ∃ q : ℚ, q ≠ 0 ∧
    ∀ k, (design A D i j q).on (A k) (B k) (D k k) := by
  obtain ⟨k,hki,hkj⟩ := third g.size i j
  let q := out (pairLines A D i j) (A k) / out (crossLines A D i j) (A k)
  let P := design A D i j q
  obtain ⟨hn,hv⟩ := g.bases_nonzero _ _ _ hki hkj
  obtain ⟨hi,hj,hi',hj'⟩ := g.bases i j
  have ha := P.via hi hi'
  have hb := P.via hj hj'
  let t := ({k,i,j} : Finset (Fin m))
  have ht : t.card = 3 := by simp [t,hki,hkj,hij]
  have hk : P.on (A k) (B k) (D k k) := by
    apply P.derive g.moments (t := faceLines A D (univ \ t))
    · rw [faceLines,List.length_map,length_toList,card_sdiff_of_subset (subset_univ _),
        card_univ,Fintype.card_fin,ht]; have := g.size;omega
    · intro b h₁
      by_cases h₂ : b=i
      · subst b;exact .inl ha
      by_cases h₃ : b=j
      · subst b;exact .inl hb
      exact .inr (g.face_vanish _ (by simp [t,h₁,h₂,h₃]))
    · exact (g.face_ne _ (by simp [t])).2
    change out _ _ - q * out _ _ = 0
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hv).symm
  refine ⟨q,div_ne_zero hn hv,fun b => ?_⟩
  have he (u : Fin m) (hu : u ∈ t) : P.on (A u) (B u) (D u u) := by
    simp only [t,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact hk
    · exact ha
    exact hb
  by_cases hu : b ∈ t
  · exact he _ hu
  let s := univ \ insert b t
  have he' := g.face_ne s (i:=b) (by simp [s])
  apply P.determine g.moments _ _ he'.2 he'.1 (g.nz b b)
  · rw [faceLines,List.length_map,length_toList,show s = _ from rfl,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_insert_of_notMem hu,ht]
    have := g.size;omega
  intro u hn
  by_cases hc : u ∈ t
  · exact .inl (he _ hc)
  exact .inr (g.face_vanish _ (by simp [s,hc,hn]))
end Config

end StanleyM3.Disjoint.Plot
