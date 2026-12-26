module
public import StanleyM3.M3.BookSignal
public import StanleyM3.HighCol.GraphRows
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
open StanleyM3.Path (number at_most_one)
variable {d : ℕ → ℕ} {w ε η : ℕ}

theorem Comparison.book (q : Comparison a m s c l h u v) (hd : Free a k d)
    (hc : Common (l+h) (fun x => number x (a-k))) :
    ∃ w ε η, Book a m s k l h u v d w ε η := by
  obtain ⟨x,hx⟩ := q.exists_left
  let ε := number x (a-k)
  have count (y) (hy : y ∈ l+h) : number y (a-k) = ε := hc y hy x (by simp [hx])
  have hε : ε ≤ 1 := at_most_one (by rw [q.left x hx];have := hd.half;omega)
  have hv (y) (hy : y ∈ l+h) : part d 0 (tailQ y) = origin a k ε := by
    rw [hd.tail (q.maximal y hy),count y hy]
  obtain ⟨w,hw,hfull,hn⟩ := q.cost_first hd hv
  obtain ⟨hs,hb⟩ := q.cost_parts hd.x hfull
  have hr := q.raw_equation hd hv hs hb
  have hp := q.pos
  have hk := hd.pos
  have ne : subst a (-origin a k ε) (part d w (core l h)) ≠ 0 := by
    intro hz
    apply hn
    rw [hr,map_add,map_mul,hz,mul_zero,map_mul,map_pow,map_add,subst_at,
      origin,map_add,map_one,map_mul,map_natCast,subst_ne _ (show a-k ≠ a by omega),
      neg_add_cancel,zero_pow (show m ≠ 0 by have := q.three;omega),mul_zero,zero_add]
  have hi := q.small_lt.trans q.smaller
  have low := part_interval d w q.focus_low
  have high := part_upper d w q.focus_high
  have sm := part_upper d w q.minor_high
  by_cases he : u = v
  · subst v
    refine ⟨w,ε,0,hd,hw,hε,by decide,fun h => (h rfl).elim,count,hv,?_,?_,?_,hb,?_,?_,
      ne,low,high,sm⟩ <;> simp [kept,part,minor,origin,focus,delta,core] at hb ⊢
    exact hb
  let η := number (node u) (a-k)
  have hu := hd.small (q.totL.trans_lt hi)
  have hη := hd.bit (q.totL.trans_lt hi)
  have heq := X_pow_dvd_iff.mp hs 0 hw
  change part d 0 (forest u-forest v) = 0 at heq
  rw [subcost,sub_eq_zero] at heq
  refine ⟨w,ε,η,hd,hw,hε,hη,fun ht => ⟨he,(hd.higher ht).trans_eq q.totL⟩,
    count,hv,?_,?_,?_,hb,?_,?_,ne,low,high,sm⟩
  · rw [kept,ite_eq_right he];exact hu
  · rw [kept,ite_eq_right (Ne.symm he),← heq];exact hu
  · rw [minor,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he)];exact hs
  · rw [focus,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he)];exact hfull
  rw [focus,minor,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he),hr,hu]

theorem Book.signal (b : Book a m s k l h u v d w ε η) :
    HighCol.Signal ((mark a (core l h)).map (cost d).toRingHom) w (-origin a k ε) := by
  constructor
  · apply (C_dvd_iff_dvd_coeff ..).mpr
    intro j
    rw [coeff_map]
    exact (cost_fit b.free.x _).mp b.big j
  rw [part_evaluation b.free.x (show cost d (-origin a k ε) = C (-origin a k ε) by
    rw [map_neg,b.free.fixed_origin,map_neg])]
  exact b.nonzero

end StanleyM3.M3
