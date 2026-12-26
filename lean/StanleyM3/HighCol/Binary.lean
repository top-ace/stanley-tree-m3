module
public import StanleyM3.HighCol.Nondivisibility
public import StanleyM3.HighCol.GraphRows

/-! Presence and absence of an r-descendant are the only classes for
2r > a. Both are extremal, with opposite orientations of the same shape. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Common)
open scoped Classical
variable {d i r a b m s : ℕ} {t l h u v : Multiset RTree} {x y : RTree} {P Q : R}

def Outside (t : Multiset RTree) (d r : ℕ) : Prop :=
  ∀ i, i < d ∨ r < i → Common t (fun x => number x i)

def signed (b : ℕ) (P : R) := if b = 0 then P else -P

theorem signed_assoc (b : ℕ) (P : R) : Associated P (signed b P) := by
  unfold signed
  split
  · exact Associated.refl _
  exact ⟨-1, by simp⟩

theorem signed_dvd (b : ℕ) : signed b P ∣ Q ↔ P ∣ Q :=
  (signed_assoc b P).symm.dvd_iff_dvd_left

theorem signed_injective (b : ℕ) : Function.Injective (signed b) := by
  intro P Q h
  by_cases hb : b = 0 <;> simpa [signed, hb] using h

theorem between_shape (hd : 0 < d) (hdr : d < r) (ha : ∀ z ∈ t, z.order = r+d)
    (hc : Outside t d r)
    (hp : Between (entry d) t (fun x => number x r = b) (fun _ => 1) P) :
    Shape d r (signed b P) := by
  obtain ⟨x, hx, y, hy, hx', hy', rfl⟩ := hp
  have hxo := ha x hx
  have hyo := ha y hy
  have h₁ := at_most_one (x := x) (j := r) (by omega)
  have h₂ := at_most_one (x := y) (j := r) (by omega)
  change number x r = b at hx'
  change number y r ≠ b at hy'
  have he : form (entry d) (fun _ => 1) x y = lin d y - lin d x := by
    rw [form, inv_one, map_one, one_mul]
    rfl
  rw [he, signed]
  split
  · exact shape hd hdr (hyo.trans hxo.symm) (by omega) (by omega) (by omega)
      (fun i hi => hc i hi y hy x hx)
  rw [neg_sub]
  exact shape hd hdr (hxo.trans hyo.symm) (by omega) (by omega) (by omega)
    (fun i hi => hc i hi x hx y hy)

theorem binary (hd : 0 < d) (hdr : d < r) (ha : ∀ z ∈ t, z.order = r+d)
    (hc : Outside t d r) (b : ℕ) :
    Extremal (entry d) t (fun x => number x r = b) (fun _ => 1) := by
  refine ⟨fun x _ y _ => by rw [entry_zero, entry_zero], fun _ _ _ => one_pos, ?_, ?_, ?_⟩
  · intro P hp
    exact (signed_assoc b P).prime_iff.mpr
      (linear_prime (between_shape hd hdr ha hc hp).monic)
  · intro P Q hp hq he
    apply signed_injective b
    have hs : signed b P ∣ signed b Q :=
      (signed_dvd b).mpr (dvd_trans he (signed_assoc b Q).dvd)
    exact (linear_unique (between_shape hd hdr ha hc hp).monic
      (between_shape hd hdr ha hc hq).monic hs).symm
  intro P hp x hx y hy h1 h2 he hdiv
  exact nondivisibility hd hdr (between_shape hd hdr ha hc hp)
    ((ha y hy).trans (ha x hx).symm) (ha y hy).le (h2.trans h1.symm)
    (fun e => he (congrArg _ e)) ((signed_dvd b).mpr hdiv)

theorem entry_rows (q : M3.Pair a m s l h u v) (d : ℕ) :
    ∃ w, Rows (entry d) l h w ∧ Rows (entry d) h l w := by
  apply rows_of_pair q (graded d) (b := 1)
  · intro x hx y hy he
    have ho := (q.right y hy).trans (q.left x hx).symm
    exact q.separate hx hy ((entry_injective (d := d) ho).mp he).symm
  · simp [layer]
  · exact fun _ _ => entry_zero .. 

end StanleyM3.HighCol
