module
public import StanleyM3.Three.Boundary
public import StanleyM3.Disjoint.Paired
public import StanleyM3.Disjoint.AffPath
public import StanleyM3.Disjoint.Isolate

/-! Align the three occurrences, placing a singleton residue first.
No half-order inequality is used for the new mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}

open Finset

theorem list_three (x y z : RTree) :
    univ.val.map ![x,y,z] = x ::ₘ y ::ₘ z ::ₘ 0 := by
  rw [Fin.univ_val_map];rfl

theorem centered {f : RTree → RTree} {b d : RTree}
    (he : l.map f = h.map f) (hn : (l.map f).Nodup)
    (hx : x ∈ l) (hy : h = b ::ₘ d ::ₘ y ::ₘ 0) (hp : f y = f x) :
    ∃ D : Deck 3 l h, Index f l h D.left D.right ∧
      D.left 0 = x ∧ D.right 0 = y ∧ D.right 1 = b ∧ D.right 2 = d := by
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hx
  have hh : h = y ::ₘ b ::ₘ d ::ₘ 0 := by
    rw [hy,Multiset.cons_swap d y,Multiset.cons_swap b y]
  rw [ht,hh,Multiset.map_cons,Multiset.map_cons,hp,Multiset.cons_inj_right,
    Multiset.map_cons,Multiset.map_cons,Multiset.map_zero] at he
  obtain ⟨v,hv,hb⟩ := Multiset.mem_map.mp (show f b ∈ t.map f by simp [he])
  obtain ⟨t',ht'⟩ := Multiset.exists_cons_of_mem hv
  rw [ht',Multiset.map_cons,hb,Multiset.cons_inj_right] at he
  obtain ⟨w,hw,hd⟩ := Multiset.mem_map.mp (show f d ∈ t'.map f by simp [he])
  obtain ⟨t'',ht''⟩ := Multiset.exists_cons_of_mem hw
  rw [ht'',Multiset.map_cons,hd,Multiset.cons_inj_right,Multiset.map_eq_zero] at he
  have hl : univ.val.map ![x,v,w] = l := by rw [list_three,ht,ht',ht'',he]
  let D : Deck 3 l h := ⟨![x,v,w],![y,b,d],hl,by rw [list_three,hh]⟩
  refine ⟨D,⟨D.listL,D.listR,?_,aligned_unique D hn⟩,rfl,rfl,rfl,rfl⟩
  intro i
  fin_cases i
  · exact hp
  · exact hb.symm
  exact hd.symm

structure TripleFrame (P : Record q) (e r z σ w : ℕ) (D : Deck 3 l h)
    (b₀ : Fin 3 → ℕ) (G : R) (N : ℕ → R) : Prop extends Frame P e r z where
  initial : P.b = k
  first : Change P e σ
  index : Index (P.new e) l h D.left D.right
  old : ∀ i, Touch P (D.left i) (D.right i) (b₀ i)
  lower : NewJump P e (D.left 0) (D.right 1) σ
  upper : NewJump P e (D.left 0) (D.right 2) σ
  order : ∀ i, w = b₀ i + sumDepth (P.label e) h (D.left i)
  choice : (e=P.geo ∧ ∀ i, b₀ i=P.geo) ∨
    (e=P.geo → ∀ i, P.γ (D.right i) = P.γ (D.left i))
  row : OnCase q r z (Icc r a) (D.left 0) w G N (read z G)
  coeffs : OnProduct a r z σ G

theorem NewJump.depth (J : NewJump P e x y n) :
    Disjoint.depth (P.label e x) (P.label e y) = n := by
  rw [Disjoint.depth,Record.label,Record.label,← curve_sub,curve_order]
  exact order_at J.close J.hit

theorem Frame.triple_frame (H : Frame P e r z) (hb : P.b = k)
    (he : l.map (P.new e) = h.map (P.new e)) (hn : (l.map (P.new e)).Nodup) :
    ∃ σ w D b₀ G N, TripleFrame P e r z σ w D b₀ G N := by
  obtain ⟨σ,C⟩ := H.change
  obtain ⟨x,y,n,G,N,hx,_,hs,J,V,L,b,d,ht,hb',hd'⟩ := H.matched_row C he
  obtain ⟨D,hD,hx',hy',h₁,h₂⟩ := centered he hn hx ht hs
  choose p₀ hp using fun i => cross_contact H.trail H.disjoint (hD.mem_left i) (hD.mem_right i)
  obtain ⟨w,hw,hc⟩ := H.next.alphaorder H.trail H.disjoint (he ▸ hn)
  have hw' := hw _ hx _ (by simp [ht] : y ∈ h) hs _ J
  have hv : P.label e y = P.label e x :=
    (H.next.label_iff H.trail H.room.outer J.left J.right).mpr hs
  rw [sumDepth,listed_sum hD.right,Fin.sum_univ_three,hy',h₁,h₂,hb'.depth,hd'.depth,hv,same_depth] at hw'
  have hw'' : w = n+2*σ := by omega
  refine ⟨σ,w,D,p₀,G,N,H,hb,C,hD,hp,by rwa [hx',h₁],by rwa [hx',h₂],
    fun i => hw _ (hD.mem_left i) _ (hD.mem_right i) (hD.paired i) _ (hp i),?_,
    by rwa [hx',hw''],L⟩
  rcases hc with ⟨he,hc⟩|hc
  · exact .inl ⟨he,fun i => hc _ (hD.mem_left i) _ (hD.mem_right i) (hD.paired i) _ (hp i)⟩
  exact .inr fun h₀ i => hc h₀ _ (hD.mem_left i) _ (hD.mem_right i) (hD.paired i)

end StanleyM3.Three

