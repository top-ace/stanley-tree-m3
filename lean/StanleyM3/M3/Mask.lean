module
public import StanleyM3.M3.ClassSplit

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

def maskValue (w : Multiset R) (A : R) := (w.map (fun b => A-b)).prod

theorem mask_zero {w : Multiset R} (h : A ∈ w) : maskValue w A = 0 := by
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem h
  simp [maskValue]

theorem Pure.start (h : StanleyM3.Pure i A) (hn : A ≠ 0) : Starts i A := by
  refine ⟨agree_zero.mpr (fun j hj => layer_pure_zero h hj.ne),?_⟩
  rwa [layer,h,coeff_C_mul_X_pow,ite_eq_left rfl]

theorem mask_start {w : Multiset R} (h : A ∉ w) (ha : Pure k A) (hw : ∀ b ∈ w, Pure k b) :
    Starts (w.card*k) (maskValue w A) := by
  induction w using Multiset.induction_on with
  | empty => simp [maskValue,starts_zero,layer]
  | cons b w ih =>
    rw [Multiset.mem_cons,not_or] at h
    have hv : Pure k (A-b) := by rw [Pure,map_sub,ha,hw b (by simp),map_sub,sub_mul]
    rw [Multiset.card_cons,Nat.succ_mul,add_comm]
    rw [maskValue,Multiset.map_cons,Multiset.prod_cons]
    exact (Pure.start hv (sub_ne_zero.mpr h.1)).mul
      (ih h.2 (fun z hz => hw z (by simp [hz])))

variable {S : Type} [CommRing S] {π : R →+* S} {f : RTree → R}

theorem Match.mask {g : RTree → S} (π : R →+* S) (w : Multiset R) (B : R)
    (hm : ∀ t ≤ w.card, Match l h (fun x => π (B+f x)^t*g x)) :
    Match l h (fun x => π (maskValue w (f x)) * g x) := by
  suffices aux : ∀ i j, i+j ≤ w.card →
      ∀ z : Multiset R, z.card=j →
      Match l h (fun x => π (maskValue z (f x)) * π (B+f x)^i * g x) by
    simpa only [pow_zero,mul_one] using aux 0 w.card (by omega) w rfl
  intro i j hij z hz
  subst j
  induction z using Multiset.induction_on generalizing i with
  | empty =>
    simpa [maskValue] using hm i (by omega)
  | cons c z ih =>
    rw [Multiset.card_cons] at hij
    refine ((ih (i+1) (by omega)).minus ((ih i (by omega)).scale (π (B+c)))).congr ?_
    intro x _
    rw [show maskValue (c ::ₘ z) (f x) = (f x-c)*maskValue z (f x) by simp [maskValue],
      map_mul,map_sub,map_add,map_add]
    ring

theorem map_split {g : RTree → S} {b : S} (k : RTree → S)
    (he : l = u+v) (hu : ∀ x ∈ u, g x = b) (hv : ∀ x ∈ v, g x = 0) :
    (l.map (fun x => g x*k x)).sum = b*(u.map k).sum := by
  rw [he,Multiset.map_add,Multiset.sum_add,← scalar_sum]
  have eq : u.map (fun x => g x*k x) = u.map (fun x => b*k x) :=
    Multiset.map_congr rfl (fun x hx => by rw [hu x hx])
  have ez : v.map (fun x => g x*k x) = v.map (fun _ => (0:S)) :=
    Multiset.map_congr rfl (fun x hx => by rw [hv x hx,zero_mul])
  rw [eq,ez]
  simp

theorem ClassSplit.isolate (s : ClassSplit f l h) (π : R →+* S) (g : RTree → S)
    (hm : Match l h (fun x => π (maskValue s.mask (f x)) * g x)) :
    π (maskValue s.mask (f s.base))*(s.ls.map g).sum =
    π (maskValue s.mask (f s.base))*(s.hs.map g).sum := by
  have he (x) (hx : x ∈ s.ls+s.hs) : π (maskValue s.mask (f x)) = π (maskValue s.mask (f s.base)) :=
    by rw [s.same x hx]
  have hz (x) (hx : x ∈ s.lt+s.ht) : π (maskValue s.mask (f x)) = 0 := by
    rw [mask_zero (s.hit x hx),map_zero]
  unfold Match at hm
  exact (map_split g s.left (fun z hz' => he z (by simp [hz']))
    (fun z hz' => hz z (by simp [hz']))).symm.trans (hm.trans
      (map_split g s.right (fun z hz' => he z (by simp [hz']))
        (fun z hz' => hz z (by simp [hz']))))

theorem cancel_start (hs : Starts k A) (he : Agree n (A*F) (A*G)) :
    Agree (n-k) F G := by
  by_cases hh : F=G
  · subst G;exact Agree.refl _ _
  have h := agree_sub.mpr he
  rw [← mul_sub] at h
  have h₁ := starts (sub_ne_zero.mpr hh)
  have h₂ := hs.mul h₁
  have h₃ := h.le_first h₂.ne
  rw [h₂.first_eq] at h₃
  exact agree_sub.mp (h₁.1.mono (by omega))

end StanleyM3.M3
