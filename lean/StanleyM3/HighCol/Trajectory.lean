module
public import StanleyM3.HighCol.RayFactors

/-! Evaluation along u = 1 + βt. At the first surviving cost, changing
β does not change the answer. Applied to a product this recovers the
entire polynomial of its linear labels up to its constant term. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β : ℚ} {F : R}
variable {l h u v : Multiset RTree} {x : RTree}

def travel (β : ℚ) : ℚ[X][X] →+* ℚ[X] := eval₂RingHom (compRingHom (1+C β*X)) X

theorem travel_C (F : ℚ[X]) (β : ℚ) :
    travel β (C F) = F.comp (1+C β*X) := eval₂_C _ _

theorem travel_X (β : ℚ) : travel β X = X := eval₂_X _ _

theorem travel_zero (F : ℚ[X][X]) (β : ℚ) :
    (travel β F).coeff 0 = (F.coeff 0).eval 1 := by
  have e := congrArg (travel β) (X_mul_divX_add F)
  rw [← e, map_add, map_mul, travel_X, travel_C, coeff_add, coeff_X_mul_zero, zero_add,
    coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem travel_linear {F : ℚ[X][X]} (h : F.coeff 0 = 1-X) (β : ℚ) :
    (travel β F).coeff 1 = (F.coeff 1).eval 1 - β := by
  have e := congrArg (travel β) (X_mul_divX_add F)
  rw [← e, map_add, map_mul, travel_X, travel_C, coeff_add, coeff_X_mul, travel_zero,
    coeff_divX, h, sub_comp, one_comp, X_comp, show (1:ℚ[X]) - (1+C β*X) = -(C β*X) by ring,
    coeff_neg, coeff_mul_X, coeff_C_zero, sub_eq_add_neg]

theorem travel_initial {F : ℚ[X][X]} (h : X^n ∣ F) (β : ℚ) :
    (travel β F).coeff n = (F.coeff n).eval 1 := by
  obtain ⟨G, rfl⟩ := h
  rw [map_mul, map_pow, travel_X, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, travel_zero]

theorem beam_dvd (a k ε : ℕ) (Z : ℚ) (h : X^n ∣ M3.cost d F) :
    X^n ∣ beam a k ε d Z F := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [beam_coeff, show M3.part d i F = 0 from X_pow_dvd_iff.mp h i hi, map_zero]

def branchLin (k ε : ℕ) (Z β : ℚ) (x : RTree) : ℚ :=
  (label k x : ℚ) + ((label k x : ℚ)+ε)*Z - β

theorem single_travel (hd : Free a k d) (hk : d k = 1) (hx : x.order = a)
    (hn : number x (a-k) = ε) (Z β : ℚ) :
    X ∣ travel β (beam a k ε d Z x.Q) ∧
    (travel β (beam a k ε d Z x.Q)).coeff 1 = branchLin k ε Z β x := by
  constructor
  · rw [X_dvd_iff, travel_zero, beam_zero hd hx hn]
    simp
  rw [travel_linear (beam_zero hd hx hn Z), beam_one hd hk hx hn Z]
  simp [branchLin]

theorem edge_coeff {F G : ℚ[X]} (hf : X ∣ F) (hg : X^n ∣ G) :
    (F*G).coeff (n+1) = F.coeff 1 * G.coeff n := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [mul_mul_mul_comm, ← pow_succ', coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_X_mul, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  simp [coeff_mul]

theorem travel_forest (hd : Free a k d) (hk : d k = 1)
    (ha : ∀ x ∈ l, x.order = a) (hc : ∀ x ∈ l, number x (a-k) = ε) (Z β : ℚ) :
    X^l.card ∣ travel β (beam a k ε d Z (forest l)) ∧
    (travel β (beam a k ε d Z (forest l))).coeff l.card = (l.map (branchLin k ε Z β)).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    obtain ⟨hf, he⟩ := single_travel hd hk (ha x (Multiset.mem_cons_self ..))
      (hc x (Multiset.mem_cons_self ..)) Z β
    obtain ⟨hg, hh⟩ := ih (fun y hy => ha _ (Multiset.mem_cons_of_mem hy))
      (fun y hy => hc _ (Multiset.mem_cons_of_mem hy))
    rw [forest_cons, map_mul, map_mul, Multiset.card_cons, pow_succ', Multiset.map_cons,
      Multiset.prod_cons, edge_coeff hf hg, he, hh]
    exact ⟨mul_dvd_mul hf hg, rfl⟩

def sectionPoly (a k ε : ℕ) (d : ℕ → ℕ) (m : ℕ) (l h : Multiset RTree) (Z : ℚ) : ℚ[X] :=
  (beam a k ε d Z (M3.core l h)).coeff m

theorem section_value (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (Z β : ℚ) :
    (sectionPoly a k ε d m l h Z).eval 1 =
      (l.map (branchLin k ε Z β)).prod - (h.map (branchLin k ε Z β)).prod := by
  have hl := (travel_forest b.free hk q.left
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inl hx))) Z β).2
  have hr := (travel_forest b.free hk q.right
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inr hx))) Z β).2
  rw [q.lenL] at hl
  rw [q.lenR] at hr
  rw [sectionPoly, ← travel_initial (beam_dvd a k ε Z b.big) β, M3.core,
    map_sub, map_sub, coeff_sub, hl, hr]

theorem section_degree (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (Z : ℚ) :
    (sectionPoly a k ε d m l h Z).natDegree ≤ m := by
  rw [sectionPoly, M3.core, map_sub, coeff_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((beam_forest_degree b.free hk q.left _ _ _).trans_eq q.lenL)
    ((beam_forest_degree b.free hk q.right _ _ _).trans_eq q.lenR))

end StanleyM3.HighCol
