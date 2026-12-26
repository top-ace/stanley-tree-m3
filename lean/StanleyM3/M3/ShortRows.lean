module
public import StanleyM3.M3.SlopeConstant

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {π : R →+* S}
variable (J : Precision n π) (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
variable (hc : Clear r u v) (hr : r < a) (hw : a < 2*r)

theorem match_two {f g : RTree → S}
    (h₁ : Match l h (fun x => f x*g x)) (h₂ : Match l h (fun x => f x*g x^2))
    (he : ∀ x ∈ l+h, (g x - 1)^2=0) : Match l h f := by
  refine ((h₁.scale 2).minus h₂).congr ?_
  intro x hx
  linear_combination -f x * he x hx

theorem match_square {f g : RTree → S}
    (h₁ : Match l h (fun x => f x*g x)) (h₂ : Match l h (fun x => f x*g x^2))
    (h₃ : Match l h (fun x => f x*g x^3))
    (h₄ : Match l h (fun x => f x^2*g x^2)) (h₅ : Match l h (fun x => f x^2*g x^3))
    (he : ∀ x ∈ l+h, (g x-1)^3 = 0)
    (hw : ∀ x ∈ l+h, (g x-1)^2*(f x^2-f x)=0) : Match l h (fun x => f x^2) := by
  refine (((h₄.scale 3).minus (h₅.scale 2)).plus
    (((h₃.minus (h₂.scale 2)).plus h₁).scale 3)).congr ?_
  intro x hx
  linear_combination (3*f x-2*f x^2)*he x hx - 3 * hw x hx

include J
theorem Precision.step (h : Agree d x.Q y.Q) (k : ℕ) (hn : n ≤ k*d) :
    (π y.Q * revQ π x - 1)^k = 0 := by
  have e : π y.Q * revQ π x - 1 = π (y.Q-x.Q) * revQ π x := by
    rw [map_sub,sub_mul,revQ,Ring.mul_inverse_cancel _ (J.attach _)]
  have hh := J.eq.mpr (((agree_sub.mpr h.symm).pow_zero k).mono hn)
  rw [map_zero] at hh
  rw [e,mul_pow,← map_pow,hh,zero_mul]

theorem Precision.step_weighted (h : Agree d x.Q y.Q) (k : ℕ) (hn : n ≤ k*d+1)
    (hc : layer F 0 = 0) :
    (π y.Q * revQ π x - 1)^k * π F = 0 := by
  have e : π y.Q * revQ π x - 1 = π (y.Q-x.Q) * revQ π x := by
    rw [map_sub,sub_mul,revQ,Ring.mul_inverse_cancel _ (J.attach _)]
  have hf : Agree 1 F 0 := agree_zero.mpr fun i hi => by rw [show i=0 by omega,hc]
  have hh := J.eq.mpr ((((agree_sub.mpr h.symm).pow_zero k).vanish_mul hf).mono hn)
  rw [map_zero] at hh
  rw [e,mul_pow,mul_right_comm,← map_pow,← map_mul,hh,zero_mul]

theorem Precision.pull {f : RTree → R} (hf : Match l h (fun x => π (f x))) :
    Agree n (l.map f).sum (h.map f).sum := by
  rw [← J.eq,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  exact hf

include q hc hw hr

theorem Precision.first_two (A : S) (hn : n+a+r ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope r x) * (A*revQ π x)) ∧
    Match l h (fun x => π (slope r x) * (A*revQ π x)^2) := by
  refine ⟨((J.m1 q hc (by omega)).scale A).congr ?_,
    ((J.m2 q hc hr.le hw hn).scale (A^2)).congr ?_⟩
  · intro z _;ring
  intro z hz
  rw [show slope a z = 1 from top_deriv (q.maximal z hz),map_one];ring

include hp
theorem Precision.linear_sum (hn : n+a+r ≤ (m-1)*a+s+1) (hd : n ≤ 2*(a-r)) :
    Agree n (l.map (slope r)).sum (h.map (slope r)).sum := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨h₁,h₂⟩ := J.first_two q hc hr hw (π x.Q) hn
  apply J.pull
  refine match_two (g:=fun z => π x.Q * revQ π z) h₁ h₂ ?_
  intro z hz
  exact J.step (hp.layers.qagree q (Nat.sub_le ..) hz (by simp [hx])) 2 hd

theorem Precision.quadratic_sum (hn : n+a+a+r ≤ (m-1)*a+s+1) (hd : n ≤ 2*(a-r)+1) :
    Agree n (l.map fun z => slope r z^2).sum (h.map fun z => slope r z^2).sum := by
  obtain ⟨x,hx⟩ := q.exists_left
  let A := π x.Q
  let g := fun z => A * revQ π z
  let f := fun z => π (slope r z)
  obtain ⟨h₁,h₂⟩ := J.first_two q hc hr hw A (by omega)
  have h₃ : Match l h (fun z => f z*g z^3) := by
    refine ((J.m3 q hc hr.le hr.le hw hn).scale (A^3)).congr ?_
    intro z hz; rw [show slope a z = 1 from top_deriv (q.maximal z hz),map_one]
    unfold f g;ring
  have h₄ : Match l h (fun z => f z^2*g z^2) := by
    refine ((J.m2 q hc le_rfl hw (by omega)).scale (A^2)).congr ?_
    intro z _; unfold f g;ring
  have h₅ : Match l h (fun z => f z^2*g z^3) := by
    refine ((J.m3 q hc hr.le le_rfl hw (by omega)).scale (A^3)).congr ?_
    intro z hz; rw [show slope a z = 1 from top_deriv (q.maximal z hz),map_one]
    unfold f g;ring
  have hq (z) (hz : z ∈ l+h) := hp.layers.qagree q (Nat.sub_le ..) hz
    (show x ∈ l+h by simp [hx])
  have e₁ (z) (hz : z ∈ l+h) : (g z-1)^3 = 0 := J.step (hq z hz) 3 (by omega)
  have e₂ (z) (hz : z ∈ l+h) : (g z-1)^2*(f z^2-f z) = 0 := by
    have e := J.step_weighted (hq z hz) 2 hd (slope_bit (q.maximal z hz) hw hr)
    rwa [map_sub,map_pow] at e
  apply J.pull
  exact (match_square h₁ h₂ h₃ h₄ h₅ e₁ e₂).congr fun z _ => (map_pow π _ _).symm

end StanleyM3.M3
