module
public import StanleyM3.HFT.ProfileEntries

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Profiles
open PowerSeries RTree IntegralTree
variable {A B : Type} [CommRing A] [CommRing B]
variable {x y z : RTree} {r i n : ℕ}

theorem parity_clash (a b : Z) (ha : shade a ≠ 0) (hb : shade b ≠ 0) (hab : shade (a-b) ≠ 0) :
    False := by
  rw [map_sub] at hab
  have aux (x : ZMod 2) : x ≠ 0 → x = 1 := by revert x; decide
  exact hab (sub_eq_zero.mpr ((aux _ ha).trans (aux _ hb).symm))

theorem labels {a b s t : Z} (h : IsRelPrime a b) (he : a*t = b*s) :
    a ∣ s ∧ b ∣ t ∧ a-b ∣ s-t := by
  have ha := h.dvd_of_dvd_mul_left (show a ∣ b*s by rw [← he]; exact dvd_mul_right ..)
  obtain ⟨c,hc⟩ := ha
  by_cases hna : a = 0
  · have hu := h (show b ∣ a by rw [hna]; exact dvd_zero _) (dvd_refl _)
    rw [hna,zero_sub]
    exact ⟨⟨c,hna ▸ hc⟩,hu.dvd,hu.neg.dvd⟩
  have ht : t = b*c := mul_left_cancel₀ hna (by rw [he,hc,mul_left_comm])
  exact ⟨⟨c,hc⟩,⟨c,ht⟩,⟨c,by rw [hc,ht,sub_mul]⟩⟩

theorem nonzero_minor (v : Bool) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ho : x.order = y.order) (ho' : x.order = z.order) :
    ∃ i j : Set.Ico 1 x.order,
      (entries v y i - entries v x i) * (entries v z j - entries v x j) ≠
      (entries v z i - entries v x i) * (entries v y j - entries v x j) := by
  by_contra! h
  obtain ⟨i,h₁,h₂,hn⟩ := distinguish v hxy ho
  obtain ⟨a,b,c,hab,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors _
    (sub_ne_zero.mpr (Ne.symm hn)) (entries v z i - entries v x i)
  have hc : c ≠ 0 := left_ne_zero_of_mul (ha.trans_ne (sub_ne_zero.mpr (Ne.symm hn)))
  have hl (j : ℕ) (hj : 1 ≤ j) (hj' : j < x.order) :
      a ∣ entries v y j-entries v x j ∧ b ∣ entries v z j-entries v x j ∧
        a-b ∣ entries v y j-entries v z j := by
    have e := h ⟨i,h₁,h₂⟩ ⟨j,hj,hj'⟩
    have hh : a*(entries v z j-entries v x j) = b*(entries v y j-entries v x j) := by
      apply mul_left_cancel₀ hc
      rw [← mul_assoc,← mul_assoc,ha,hb]; exact e
    have := labels hab hh
    rwa [sub_sub_sub_cancel_right] at this
  exact parity_clash a b (odd_label v (Ne.symm hxy) ho.symm (fun j h h' => (hl _ h (by omega)).1))
    (odd_label v (Ne.symm hxz) ho'.symm (fun j h h' => (hl _ h (by omega)).2.1))
    (odd_label v hyz (ho.symm.trans ho') (fun j h h' => (hl _ h (by omega)).2.2))

end StanleyM3.HFT.Profiles
