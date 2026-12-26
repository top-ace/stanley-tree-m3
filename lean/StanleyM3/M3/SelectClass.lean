module
public import StanleyM3.M3.Mask

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {π : R →+* S} {f : RTree → R} {t : ℕ}

def invPoly (n : ℕ) (x : RTree) : R := ∑ i ∈ Finset.range n, (1-x.Q)^i

theorem Precision.inverse (J : Precision n π) (x : RTree) : π (invPoly n x) = revQ π x := by
  have h : Agree 1 (1-x.Q) 0 := by
    rw [agree_sub]
    intro i hi;rw [show i=0 by omega,(bounds x).2];simp [layer]
  have e : π ((1-x.Q)^n) = 0 := by
    rw [← map_zero π,J.eq];simpa using h.pow_zero n
  apply (J.attach x).mul_right_cancel
  rw [revQ,Ring.inverse_mul_cancel _ (J.attach x),← map_mul]
  have hv : invPoly n x*x.Q = 1-(1-x.Q)^n := by
    simpa [invPoly] using geom_sum_mul_neg (1-x.Q) n
  rw [hv,map_sub,e,map_one,sub_zero]

variable (q : Pair a m s l h u u) (d' : ClassSplit f l h)
  (hh : 2*k < a) (hs : ∃ B, ∀ x ∈ l+h, slope (a-k) x = B+f x)
  (hf : ∀ x ∈ l+h, Pure k (f x))

theorem ClassSplit.select (d' : ClassSplit f l h) (π : R →+* S)
    (g : RTree → R) (B : R)
    (hm : ∀ t ≤ d'.mask.card, Match l h (fun x => π (B+f x)^t * π (g x))) :
    π (maskValue d'.mask (f d'.base)*(d'.ls.map g).sum) =
      π (maskValue d'.mask (f d'.base)*(d'.hs.map g).sum) := by
  rw [map_mul,map_mul,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  exact d'.isolate π (fun x => π (g x)) (Match.mask π d'.mask B hm)

theorem ClassSplit.actual_base (d' : ClassSplit f l h) : d'.base ∈ l := by
  conv_lhs => rw [d'.left]
  exact Multiset.mem_add.mpr (.inl d'.onL)

include q d' hh hs hf

theorem Precision.chosen (J : Precision a π) (h₁ : d'.mask.card ≤ j) (h₂ : j ≤ m-2) :
    Agree (a-d'.mask.card*k) (d'.ls.map (fun x => invPoly a x ^ j)).sum
      (d'.hs.map (fun x => invPoly a x ^ j)).sum := by
  have he := d'.extra
  have hd := d'.degree
  have hm := q.three
  have hp : 0 < j := by omega
  have hc : j*a+a ≤ (m-1)*a+s+1 := by
    have hma := Nat.mul_le_mul_right a (show j+1 ≤ m-1 by omega)
    rw [Nat.succ_mul] at hma;omega
  have base := hf _ (Multiset.mem_add.mpr (.inl d'.actual_base))
  have hm' : ∀ b ∈ d'.mask, Pure k b := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := d'.actual _ hb
    exact hf _ (Multiset.mem_add.mpr (.inr hy))
  obtain ⟨B,hB⟩ := hs
  refine cancel_start (mask_start d'.off base hm') (J.eq.mp (d'.select π _ B ?_))
  intro t ht
  refine (J.log_moment q (Nat.sub_le a k) (by omega) hp (ht.trans h₁) hc).congr ?_
  intro x hx
  rw [hB x hx,map_pow (f:=π) (invPoly a x),J.inverse]

end StanleyM3.M3
