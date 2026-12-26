module
public import StanleyM3.HighCol.Normalized

/-! Cancellation of all normalized factors with their multiplicities.
The residual products have no normalized divisor. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {b : α → ℕ} {w : ℕ} {P Q : R} {A B : Multiset R}

theorem prime_in_product (hp : Prime P) (hd : P ∣ A.prod) : ∃ Q ∈ A, P ∣ Q := by
  induction A using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero] at hd; exact (hp.not_dvd_one hd).elim
  | cons Q A ih =>
    rw [Multiset.prod_cons, hp.dvd_mul] at hd
    rcases hd with hd | hd
    · exact ⟨Q, Multiset.mem_cons_self .., hd⟩
    obtain ⟨u, hu, h⟩ := ih hd
    exact ⟨u, Multiset.mem_cons_of_mem hu, h⟩

theorem Separated.recover_le (a : Separated f s b)
    (hA : ∀ Z ∈ A, FormOf f s b Z) (hB : ∀ Z ∈ B, FormOf f s b Z)
    (hn : ∀ Z, FormOf f s b Z → ¬Z ∣ Q) (he : A.prod * P = B.prod * Q) :
    A ≤ B := by
  induction A using Multiset.induction_on generalizing B with
  | empty => exact Multiset.zero_le _
  | @cons U A ih =>
    rw [Multiset.prod_cons, mul_assoc] at he
    have hu := hA U (Multiset.mem_cons_self ..)
    have hp := a.prime U hu
    have hd : U ∣ B.prod * Q := ⟨_, he.symm⟩
    obtain ⟨V, hv, he'⟩ := prime_in_product hp ((hp.dvd_mul.mp hd).resolve_right (hn U hu))
    have heq := a.identify _ _ hu (hB V hv) he'
    subst V
    obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hv
    rw [Multiset.prod_cons, mul_assoc] at he
    exact Multiset.cons_le_cons U (ih (fun Z hZ => hA _ (Multiset.mem_cons_of_mem hZ))
      (fun Z hZ => hB _ (Multiset.mem_cons_of_mem hZ)) (mul_left_cancel₀ hp.ne_zero he))

theorem family_member (hx : x ∈ l) (hP : P ∈ family f b h x) : FormOf f (l+h) b P := by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hP
  obtain ⟨hy, hn⟩ := Multiset.mem_filter.mp hy
  exact ⟨x, Multiset.mem_add.mpr (.inl hx), y, Multiset.mem_add.mpr (.inr hy), hn, rfl⟩

theorem Rows.families (q : Rows f l h w) (a : Separated f (l+h) b) (hx : x ∈ l) (hz : z ∈ l) :
    family f b h x = family f b h z := by
  have hs (i : α) (hi : i ∈ l) := a.factor (Multiset.mem_add.mpr (.inl hi))
    (fun y hy => Multiset.mem_add.mpr (.inr hy)) (fun y hy => q.separate hi hy)
  obtain ⟨P, he, hp⟩ := hs x hx
  obtain ⟨Q, he', hq⟩ := hs z hz
  have hh := q.common x hx z hz
  rw [he, he'] at hh
  have hx' : ∀ Z ∈ family f b h x, FormOf f (l+h) b Z := fun _ => family_member hx
  have hz' : ∀ Z ∈ family f b h z, FormOf f (l+h) b Z := fun _ => family_member hz
  exact le_antisymm (a.recover_le hx' hz' hq hh) (a.recover_le hz' hx' hp hh.symm)

theorem family_card (f : α → R[X]) (b : α → ℕ) (h : Multiset α) (x : α) :
    (family f b h x).card + (h.map b).count (b x) = h.card := by
  have he := congrArg Multiset.card (Multiset.filter_add_not (fun y => b y = b x) h)
  rw [Multiset.card_add] at he
  rw [family, Multiset.card_map, Multiset.count_map, add_comm]
  exact (congrArg (· + _) (congrArg Multiset.card
    (Multiset.filter_congr (fun _ _ => eq_comm)))).trans he

theorem Rows.equal_counts (q : Rows f l h w) (a : Separated f (l+h) b)
    (hx : x ∈ l) (hz : z ∈ l) :
    (h.map b).count (b x) = (h.map b).count (b z) := by
  have h₁ := family_card f b h x
  rw [q.families a hx hz] at h₁
  exact add_left_cancel (h₁.trans (family_card f b h z).symm)

end StanleyM3.HighCol
