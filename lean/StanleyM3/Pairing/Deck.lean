module
public import StanleyM3.Pairing.Rigidity
public import StanleyM3.Pairing.Plane

/-! Enumerate the two multisets only to apply finite-dimensional linear
algebra. The slot type distinguishes equal entries with multiplicity. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

abbrev Fr := FractionRing R
abbrev emb := algebraMap R Fr

theorem emb_injective : Function.Injective emb := IsFractionRing.injective R Fr

theorem emb_ne (h : A ≠ 0) : emb A ≠ 0 := by
  rw [← map_zero emb]; exact emb_injective.ne h

structure Deck (m : ℕ) (l h : Multiset RTree) where
  left : Fin m → RTree
  right : Fin m → RTree
  listL : univ.val.map left = l
  listR : univ.val.map right = h

theorem has_deck (p : Pair a m s l h u v) : Nonempty (Deck m l h) := by
  obtain ⟨x,hx⟩ := listing l p.lenL
  obtain ⟨y,hy⟩ := listing h p.lenR
  exact ⟨x,y,hx,hy⟩

namespace Deck
variable (D : Deck m l h) {f g : RTree → R}

def tree (i : Slot m) := Sum.elim D.left D.right i

theorem left_mem (i : Fin m) : D.left i ∈ l := by
  apply Eq.mp (congrArg (fun t => D.left i ∈ t) D.listL)
  exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩

theorem right_mem (i : Fin m) : D.right i ∈ h := by
  apply Eq.mp (congrArg (fun t => D.right i ∈ t) D.listR)
  exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩

theorem mem (i : Slot m) : D.tree i ∈ l+h := by
  cases i with
  | inl i => exact Multiset.mem_add.mpr (.inl (D.left_mem i))
  | inr i => exact Multiset.mem_add.mpr (.inr (D.right_mem i))

theorem occurs (hx : x ∈ l+h) : ∃ i, D.tree i = x := by
  rcases Multiset.mem_add.mp hx with hx|hx
  · rw [← D.listL] at hx
    obtain ⟨i,_,he⟩ := Multiset.mem_map.mp hx
    exact ⟨.inl i,he⟩
  rw [← D.listR] at hx
  obtain ⟨i,_,he⟩ := Multiset.mem_map.mp hx
  exact ⟨.inr i,he⟩

def col : (RTree → R) →+* Vec Fr m where
  toFun f i := emb (f (D.tree i))
  map_one' := by funext i; exact map_one emb
  map_zero' := by funext i; exact map_zero emb
  map_add' f g := by funext i; exact map_add emb _ _
  map_mul' f g := by funext i; exact map_mul emb _ _

theorem col_apply (f : RTree → R) (i : Slot m) : D.col f i = emb (f (D.tree i)) := rfl

theorem col_congr (hfg : ∀ x ∈ l+h, f x = g x) : D.col f = D.col g := by
  funext i
  rw [col_apply,col_apply,hfg _ (D.mem i)]

theorem col_const (F : R) : D.col (fun _ => F) = emb F • (1:Vec Fr m) := by
  funext i
  rw [col_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]

theorem col_scale (F : R) (f : RTree → R) :
    D.col (fun z => F*f z) = emb F • D.col f := by
  funext i
  rw [col_apply,map_mul,Pi.smul_apply,col_apply,smul_eq_mul]

theorem col_common (he : Common (l+h) f) :
    ∃ t : Fr, D.col f = t • (1:Vec Fr m) := by
  by_cases hm : 0 < m
  · let i : Fin m := ⟨0,hm⟩
    refine ⟨emb (f (D.left i)),?_⟩
    rw [← col_const]
    exact D.col_congr (fun z hz => he z hz _ (Multiset.mem_add.mpr (.inl (D.left_mem i))))
  refine ⟨0,?_⟩
  funext i
  cases i with
  | inl i => have := i.isLt; omega
  | inr i => have := i.isLt; omega

theorem common_of_col {t : Fr} (he : D.col f = t • (1:Vec Fr m)) : Common (l+h) f := by
  intro x hx y hy
  obtain ⟨i,rfl⟩ := D.occurs hx
  obtain ⟨j,rfl⟩ := D.occurs hy
  apply emb_injective
  rw [← col_apply,← col_apply,he]
  simp

theorem contrast_col (f : RTree → R) : contrast Fr m (D.col f) = emb (bracket l h f) := by
  rw [bracket,list_sum D.listL,list_sum D.listR,map_sub,map_sum,map_sum]
  rfl

theorem apart (w : Unmatched a m s k l h u) : Apart (D.col (label k)) :=
  fun i j => emb_injective.ne (w.disjoint (D.left_mem i) (D.right_mem j))

def level (f : RTree → R) (i : ℕ) := D.col (fun x => layer (f x) i)

theorem level_congr (hfg : ∀ x ∈ l+h, Agree n (f x) (g x)) (hi : i < n) :
    D.level f i = D.level g i := D.col_congr fun x hx => hfg x hx i hi

theorem level_add (f g : RTree → R) (i : ℕ) :
    D.level (fun x => f x + g x) i = D.level f i + D.level g i := by
  funext j
  simp only [level,col_apply,Connected.layer_add,map_add,Pi.add_apply]

theorem level_sub (f g : RTree → R) (i : ℕ) :
    D.level (fun x => f x - g x) i = D.level f i - D.level g i := by
  funext j
  simp only [level,col_apply,StanleyM3.Path.layer_sub,map_sub,Pi.sub_apply]

theorem level_mul (f g : RTree → R) (i : ℕ) :
    D.level (fun x => f x*g x) i =
      ∑ p ∈ antidiagonal i, D.level f p.1 * D.level g p.2 := by
  funext j
  simp only [level,col_apply,layer,map_mul,coeff_mul,map_sum,Finset.sum_apply,Pi.mul_apply]

end Deck
end StanleyM3.Pairing

