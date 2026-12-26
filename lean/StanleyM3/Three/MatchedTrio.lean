module
public import StanleyM3.Three.Against

/-! The inverse-profile obstruction for three distinct matched
segments. Each of the two varying equations supplies one common
factor of the normalization power. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {w : Trio R[X]}

structure MatchedTrio (p : Record q) (D : Deck 3 l h) : Prop where
  paired : ∀ i, p.seg (D.left i) = p.seg (D.right i)
  distinct : Function.Injective (p.seg ∘ D.left)

theorem matched_trio (hp : p.matched) : ∃ D, MatchedTrio p D := by
  obtain ⟨D,hd⟩ := aligned q.lenL hp.1
  exact ⟨D,hd,aligned_unique D hp.2⟩

theorem det_scale {S : Type} [CommRing S] (A B U V W P Q T : S) :
    det (A+B*U) (A+B*V) (A+B*W) P Q T = B * det U V W P Q T := by
  unfold det;ring

theorem Against.portion (p : Record q) (D : Deck 3 l h)
    (h₀ : Against p.d w (fun _ => 1))
    (hr : Against p.d w (fun i => wt (segmentP p (D.left i)))) :
    Against (p.d-p.raw) w (fun i => Three.portion p (D.left i)) := by
  apply Against.remove p.raw_lt.le
  have he := hr.minus (h₀.constant (Three.base p (D.left 0)))
  apply he.same
  intro i
  rw [← base_common p (show D.left i ∈ l+h by simp [D.left_mem])
    (show D.left 0 ∈ l+h by simp [D.left_mem]),Three.base,segmentP,sub_sub_cancel]
  exact Close.refl _ _

theorem MatchedTrio.obstruction (hp : MatchedTrio p D)
    (hu : ∃ i, (w i).coeff 0 ≠ 0) (h₀ : Against p.d w (fun _ => 1))
    (hr : Against p.d w (fun i => wt (segmentP p (D.left i))))
    (hz : Against p.d w (fun i => X^p.raw * weighted p (D.left i))) : False := by
  have hh (i) : D.left i ∈ l+h := by simp [D.left_mem]
  have hd := Against.determinant hu (h₀.short (Nat.sub_le p.d p.raw)) (h₀.portion p D hr)
    (Against.remove p.raw_lt.le hz)
  have hc (i) : wt (p.seg (D.left i)).P =
      Three.base p (D.left 0) + X^p.raw * Three.portion p (D.left i) := by
    rw [← base_common p (hh i) (hh 0),Three.base,sub_add_cancel]
  have ht (i) : p.α (D.left i) = p.α (D.right i) :=
    congrArg (fun z : RTree => layer z.P p.raw) (hp.paired i)
  apply inverse_obstruction (p.order (hh 0)) (p.order (hh 1)) (p.order (hh 2))
    (hp.distinct.ne (by decide : (0 : Fin 3) ≠ 1))
    (hp.distinct.ne (by decide : (0 : Fin 3) ≠ 2))
    (hp.distinct.ne (by decide : (1 : Fin 3) ≠ 2)) (EndData.common_all D ht)
  change X^p.d ∣ det _ _ _ (weighted p (D.left 0))
    (weighted p (D.left 1)) (weighted p (D.left 2))
  rw [hc 0,hc 1,hc 2,det_scale]
  have he := mul_dvd_mul (dvd_refl ((X:R[X])^p.raw)) hd
  rwa [← pow_add,Nat.add_sub_of_le p.raw_lt.le] at he

end StanleyM3.Three

