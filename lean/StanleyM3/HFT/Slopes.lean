module
public import StanleyM3.HFT.LinearMatch
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {w : RTree}

variable {s t' : Multiset RTree}

def Active (r j : ℕ) (x : RTree) :=
  x.order = j ∨ (x.order = r ∧ ∃ z ∈ x.children, z.order = j)

def Attained (r j : ℕ) (s t : Multiset RTree) :=
  ∃ x ∈ s+t, Active r j x

def Slope (π : R →+* E) (r j : ℕ) (x : RTree) (B : E[X]) :=
  (x.order < j ∧ B = 0) ∨
  (x.order = j ∧ B = 1) ∨
  (x.order = r ∧ Missing j x ∧ ∃ c, B = C c) ∨
  (x.order = r ∧ ∃ z v c, WithChild j x z v ∧ B = S π v c)

omit [CharZero E] in
theorem slope_active {B : E[X]} (hj : j < r) (ha : Active r j x) (hs : Slope π r j x B) :
    B ≠ 0 ∧ x.order = j + B.natDegree := by
  rcases hs with ⟨h,_⟩|⟨h,rfl⟩|⟨h,hm,_⟩|⟨_,z,v,c,h,rfl⟩
  · unfold Active at ha; exfalso; rcases ha with e|⟨e,_⟩ <;> omega
  · simp [h]
  · rcases ha with e|⟨_,z,hz,he⟩
    · omega
    · exact (hm _ hz he).elim
  · exact ⟨(slope_info π v c).1.ne_zero,by rw [(slope_info π v c).2.1,upper_order h]⟩

omit [CharZero E] in
theorem collision {B B' : E[X]} (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hne : x ≠ y) (hx : Active r j x) (sx : Slope π r j x B) (sy : Slope π r j y B')
    (hsx : x.order = r → Short j x) (hsy : y.order = r → Short j y)
    (hnx : x.order = r → π x.U ≠ 0) (hny : y.order = r → π y.U ≠ 0)
    (ht : x.order = r → y.order = r → ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (he : x.D.map π * B' = y.D.map π * B) : False := by
  obtain ⟨h0,hd⟩ := slope_active hj hx sx
  have h0' : B' ≠ 0 := by
    intro e
    rw [e,mul_zero] at he
    exact mul_ne_zero (y.D_monic.map π).ne_zero h0 he.symm
  have ht' := congrArg natDegree he
  rw [natDegree_mul (x.D_monic.map π).ne_zero h0',
    natDegree_mul (y.D_monic.map π).ne_zero h0,
    x.D_monic.natDegree_map,y.D_monic.natDegree_map,D_degree,D_degree] at ht'
  have subst (w : RTree) (b : E[X]) (h : Slope π r j w b) (hn : b ≠ 0)
      (hd : w.order = j + b.natDegree) :
      (w.order = j ∧ b = 1) ∨ (w.order = r ∧ ∃ z v c, WithChild j w z v ∧ b = S π v c) := by
    rcases h with ⟨_,e⟩|h|⟨e,_,c,rfl⟩|h
    · contradiction
    · exact Or.inl h
    · rw [natDegree_C] at hd; omega
    · exact Or.inr h
  rcases subst x _ sx h0 hd with ⟨ex,rfl⟩|⟨ex,z,v,c,h,rfl⟩ <;>
    rcases subst y _ sy h0' (by omega) with ⟨ey,rfl⟩|⟨ey,w,v',c',h',rfl⟩
  · rw [mul_one,mul_one] at he
    have ed := low_equal hi hj (low_whole ex) (low_whole ey) he
    exact hne (barred_injective (congrArg (Polynomial.map barR) ed))
  · rw [mul_one,mul_comm] at he
    exact collide_whole hi hj hb.le ey ex h' (hny ey) he.symm
  · rw [mul_one,mul_comm] at he
    exact collide_whole hi hj hb.le ex ey h (hnx ex) he
  · exact collide_max hi hj hb ex ey h h' (hsx ex) (hsy ey) (ht ex ey) hne he

variable (H : IntermediateField (lower π (j-1)) E)

def liftLow (f : R[X]) : H[X] :=
  (f.map (coord π (j-1))).map (algebraMap (lower π (j-1)) H)

theorem lift_back (h : LowPoly j N) :
    (liftLow H N).map (algebraMap H E) = N.map π := by
  rw [liftLow,Polynomial.map_map,← IsScalarTower.algebraMap_eq,coord_back π h]

theorem line_exists (hj : j < r) (hb : r < 2*j)
    (l m : H) (h : (x.order = r ∧ Short j x ∧
      π (translated r j x) = l.val * π (p j) + m.val) ∨ x.order ≤ j) :
    ∃ a b : H[X], atU (π (p j)) a b = x.D.map π ∧ Slope π r j x (b.map (algebraMap H E)) := by
  rcases h with ⟨hx,hs,hv⟩ | hx
  · rcases shape x j with hm|⟨z,v,hc⟩
    · let B := C (theta j x)
      have hB : LowPoly j B := low_theta hs (by omega)
      refine ⟨liftLow H (A j x) + C m,liftLow H B + C l,?_,?_⟩
      · rw [atU,Polynomial.map_add,Polynomial.map_add,lift_back H (low_A _ _),lift_back H hB,
          missing_form hs (by omega) (by omega) hm,hx]
        simp only [B,Polynomial.map_C,Polynomial.map_add,Polynomial.map_mul,hv,
          IntermediateField.algebraMap_apply,map_add,map_mul]
        ring
      · rw [Polynomial.map_add,lift_back H hB,Polynomial.map_C]
        exact Or.inr (Or.inr (Or.inl ⟨hx,hm,π (theta j x) + l.val,by rw [Polynomial.map_C,map_add]; rfl⟩))
    · let B := v.D + C (theta j x)
      have := upper_order hc
      have hB : LowPoly j B := LowPoly.add (cut_tree (by omega : v.order ≤ j-1))
        (low_theta hs (by omega))
      refine ⟨liftLow H (A j x) + C m,liftLow H B + C l,?_,?_⟩
      · rw [atU,Polynomial.map_add,Polynomial.map_add,lift_back H (low_A _ _),lift_back H hB,
          child_form hs hc (by omega),hx]
        simp only [B,Polynomial.map_C,Polynomial.map_add,Polynomial.map_mul,hv,
          IntermediateField.algebraMap_apply,map_add,map_mul]
        ring
      · rw [Polynomial.map_add,lift_back H hB,Polynomial.map_C]
        refine Or.inr (Or.inr (Or.inr ⟨hx,z,v,π v.U + π (theta j x) + l.val,hc,?_⟩))
        simp only [B,S,D_eq,Polynomial.map_add,Polynomial.map_C,IntermediateField.algebraMap_apply,
          map_add,add_assoc]
  · rcases hx.eq_or_lt with e|e
    · refine ⟨liftLow H (A j x),1,?_,Or.inr (Or.inl ⟨e,Polynomial.map_one _⟩)⟩
      rw [atU,lift_back H (low_A _ _),Polynomial.map_one,mul_one,remove_top e,
        Polynomial.map_add,Polynomial.map_C]
    · refine ⟨liftLow H x.D,0,?_,Or.inl ⟨e,Polynomial.map_zero _⟩⟩
      rw [atU,lift_back H (show LowPoly j x.D from cut_tree (Nat.le_sub_one_of_lt e)),
        Polynomial.map_zero,mul_zero,add_zero]

end StanleyM3.HFT.High
