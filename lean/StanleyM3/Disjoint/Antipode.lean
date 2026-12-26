module
public import StanleyM3.Disjoint.Invariant

/-! In a finite rational orbit an absent half-turn leaves only trace
minus one for a nonidentity rotation. At most two distinct images
of a fixed nonzero vector can have any one trace. -/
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

theorem perpendicular (h : Wide A B) (hx : x ≠ 0)
    (hy : bil A B x y=0) (hz : bil A B x z=0) : det y z=0 := by
  have he : det y z • x = det x z • y + det y x • z := by
    ext <;> simp [det] <;> ring
  have hh := congrArg (bil A B x) he
  rw [bil_add,bil_scale,bil_scale,bil_scale,hy,hz,mul_zero,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right (bil_pos h hx).ne'

theorem orbit_pair (h : Wide A B) (hx : x ≠ 0)
    (g : Motion A B L) (g' : Motion A B M)
    (ht : tr L = tr M) (hne : L x ≠ M x) :
    L x + M x = tr L • x := by
  let t := -(tr L)/2
  have he (N : V →ₗ[ℚ] V) (p : Motion A B N) (ht' : tr L = tr N) :
      bil A B x (N x + t • x) = 0 ∧
      bil A B (N x + t • x) (N x + t • x) = (1+t*tr L+t^2)*bil A B x x := by
    have h₀ := p.pair x
    rw [← ht'] at h₀
    constructor
    · rw [bil_add,bil_scale];unfold t;linear_combination h₀/2
    rw [bil_self,p.bil_eq,bil_symm _ _ (N x) x]
    linear_combination t*h₀
  let y := L x + t • x
  let z := M x + t • x
  obtain ⟨hy,hy'⟩ := he _ g rfl
  obtain ⟨hz,hz'⟩ := he _ g' ht
  have hq : bil A B y y = bil A B z z := hy'.trans hz'.symm
  have hyz : y ≠ z := fun hv => hne (add_right_cancel hv)
  have hn : y ≠ 0 := by
    intro hv
    have h₁ := bil_pos h (show z ≠ 0 by intro hh;exact hyz (hv.trans hh.symm))
    rw [← hq,hv] at h₁
    simp [bil] at h₁
  obtain ⟨c,hc⟩ := parallel (v:=z) hn (perpendicular h hx hy hz)
  have hp := bil_pos h hn
  rw [hc,bil_scale,bil_symm _ _ (c • y) y,bil_scale] at hq
  have he' : c^2=1 := by
    apply mul_right_cancel₀ hp.ne'
    rwa [one_mul,pow_two,mul_assoc,eq_comm]
  have hm := (sq_eq_one_iff.mp he').resolve_left (fun h => hyz (by rw [hc,h,one_smul]))
  rw [hm,neg_one_smul] at hc
  have hv : y + z = 0 := by rw [hc,add_neg_cancel]
  unfold y z at hv
  rw [add_add_add_comm,← add_smul] at hv
  rw [eq_neg_of_add_eq_zero_left hv,← neg_smul,show -(t+t)=tr L by unfold t;ring]

def Antipodal (A : Fin m → V) := ∀ i, ∃ j, normed A j = -normed A i

namespace Config
variable (g : Config A B D a)
include g

theorem right_injective : Function.Injective B := by
  intro i j he
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := third g.size i j
  apply g.clean k i j hn
  rw [g.node k i (g.off k i hk),g.node k j (g.off k j hk'),he,det_self]

theorem nonzero : ∃ i, normed A i ≠ 0 := by
  let i : Fin m := ⟨0,by have := g.size;omega⟩
  obtain ⟨j,hj,_⟩ := third g.size i i
  by_contra! he
  exact hj (normed_inj g.left_injective ((he j).trans (he i).symm))

theorem half_turn : HasHalf (normed A) (normed B) := by
  obtain ⟨i,hi⟩ := g.nonzero
  choose T hT ht using fun j => g.mirror i j
  let S (j) := (T i).comp (T j)
  have hs (j) : Motion (normed A) (normed B) (S j) :=
    compose g.left_injective g.right_injective (hT i) (hT j)
  have hp (j) := ht j i j (det_self _)
  have hu : Function.Injective (fun j => S j (normed A i)) := by
    intro j k he
    exact normed_inj g.right_injective ((hp j).symm.trans
      (((hT i).invol.injective he).trans (hp k)))
  have he : S i (normed A i) = normed A i := (hT i).invol _
  by_contra hn
  have htr (j : Fin m) (hj : j ≠ i) : tr (S j) = -1 :=
    (hs j).odd (wide_norm g) hi hn (fun h => hj (hu (h.trans he.symm)))
  obtain ⟨j,hj,_⟩ := third g.size i i
  obtain ⟨k,hk,hkj⟩ := third g.size i j
  have hpos : 0 < (univ \ ({i,j,k} : Finset (Fin m))).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have he' : ({i,j,k} : Finset (Fin m)).card = 3 := by
      simp [hj.symm,hk.symm,hkj.symm]
    have := g.size;omega
  obtain ⟨l,hl⟩ := card_pos.mp hpos
  obtain ⟨hl,hj',hk'⟩ : l ≠ i ∧ l ≠ j ∧ l ≠ k := by simpa using hl
  have hm (l) (hl : l ≠ i) (hl' : l ≠ j) := orbit_pair (wide_norm g) hi (hs j) (hs l)
    ((htr j hj).trans (htr l hl).symm) (hu.ne hl'.symm)
  exact hk' (hu (add_left_cancel ((hm l hl hj').trans (hm k hk hkj).symm)))

theorem opposite : Antipodal A ∧ Antipodal B := by
  obtain ⟨L,hL,hh⟩ := g.half_turn
  constructor
  · intro i
    obtain ⟨j,hj⟩ := hL.first.at_point i
    exact ⟨j,hj.symm.trans (hh _)⟩
  intro i
  obtain ⟨j,hj⟩ := hL.second.at_point i
  exact ⟨j,hj.symm.trans (hh _)⟩

end Config

namespace Config
variable (g : Config A B D a)
include g

theorem center_free (i : Fin m) : normed A i ≠ 0 := by
  intro h
  have hh (j) : normed B j=0 := by
    obtain ⟨L,_,hL⟩ := g.mirror i j
    rw [← hL i j (det_self _),h,map_zero]
  obtain ⟨j,hj,_⟩ := third g.size i i
  exact hj (normed_inj g.right_injective ((hh j).trans (hh i).symm))

theorem opposite_neq (h : normed A j = -normed A i) : i ≠ j := by
  rintro rfl
  have he : (2:ℚ) • normed A i = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero,← h]
  exact g.center_free i ((smul_eq_zero.mp he).resolve_left (by norm_num))

theorem opposite_parallel {p q : Fin m}
    (hi : normed A p = -normed A i) (hj : normed B q = -normed B j) :
    det (D i j) (D p q) = 0 := by
  obtain ⟨L,_,hL⟩ := g.mirror i j
  obtain ⟨k,hk⟩ := g.direction i j p
  have he : normed B k=normed B q := by
    rw [← hL _ _ hk,hi,map_neg,hL i j (det_self _),hj]
  rwa [g.right_injective.eq_iff.mp (sub_left_inj.mp he)] at hk

end Config

end StanleyM3.Disjoint.Plot
