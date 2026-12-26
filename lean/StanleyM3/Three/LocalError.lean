module
public import StanleyM3.Three.RouteSpace

/-! The local completion error is linear in the current omitted
coefficients and one extra column. The latter is the first omitted
layer at the original failure or the previous normalized mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {W : Space} {f : RTree → RTree}

def localError (f : RTree → RTree) (i : ℕ) (x : RTree) :=
  E (f x) i - routeProduct i (f x)

theorem space_sub {f g : RTree → R} (hf : D.InSpace W f) (hg : D.InSpace W g) :
    D.InSpace W (fun x => f x - g x) := by
  intro i
  rw [D.level_sub]
  exact W.sub_mem (hf _) (hg _)

theorem local_error (p : Record q) (P : List RTree) (hi : 0 < i)
    (hp : ∀ x ∈ l+h, Present (f x) i)
    (ha : ∀ x ∈ l+h, 2*i < (f x).order)
    (hu : ∀ x ∈ l+h, upper (f x) i = Path.plug P (p.seg x))
    (hr : ∀ x ∈ l+h, route (f x) i = P ++ [p.seg x])
    (he : Common (l+h) (fun x => StanleyM3.Path.earlier (f x) i))
    (h₁ : (1:V) ∈ W) (hs : D.InSpace W (segmentP p))
    (hc : D.col (fun x => layer (f x).P i) ∈ W) :
    D.InSpace W (localError f i) := by
  have hh := space_common D h₁ he
  have hb := space_layer D (f := fun x => layer (f x).P i)
    (fun _ _ => layer_pure _ i) hc
  have hv : D.InSpace W (fun x => (upper (f x) i).P) := by
    apply (Deck.InSpace.path (Y := p.seg) hs (fun _ hx => p.order hx) P).congr
    intro x hx
    rw [hu _ hx]
  have hq := hv.attach (n := i) (fun _ hx => (hp _ hx).upper_order hi)
  apply (space_sub ((hh.add hb).add hq) (hs.fixed (off P))).congr
  intro x hx
  rw [localError,firstmark _ hi (ha _ hx),ite_eq_left (hp _ hx),routeProduct,Path.product,
    hr _ hx,off_append,off_single]
  rfl

theorem lead_signal (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    layer (markRow p.b x) p.raw - layer (markRow p.b y) p.raw = p.α x - p.α y := by
  rw [mark_route p hx _ p.raw_lt,mark_route p hy _ p.raw_lt,route_lead tr hx hy]

theorem lead_member (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hc : track D (signal p) 0 ∈ W) : D.col p.α ∈ W := by
  rw [signal_level,Nat.add_zero] at hc
  exact linear_shift D h₁ (fun _ hx _ hy => (lead_signal tr hx hy).symm) hc

def Supplies (p : Record q) (D : Deck 3 l h) (T : RTree → R[X]) :=
  Observable a k l h T ∧ ∀ W : Space, (1:V) ∈ W → track D T 0 ∈ W →
    D.InSpace W (segmentP p) → Held D W (p.d+p.raw) (errorMark p)

theorem initial_supply (p : Record q) (hb : p.b = k) (D : Deck 3 l h) :
    Supplies p D (rawA k) := by
  refine ⟨.atom .original,?_⟩
  intro W h₁ hc hs
  obtain ⟨y,hy⟩ := q.exists_left
  have hy' : y ∈ l+h := by simp [hy]
  let P := route y (p.b-p.d)
  have he : D.col (fun x => layer (id x : RTree).P p.b) ∈ W := by
    have hh : track D (rawA k) 0 = D.col (fun x => layer (id x : RTree).P p.b) := by
      change track D (columnAt k Q) 0 = _
      rw [track_level,Nat.add_zero,hb]
      apply D.col_congr
      intro z hz
      exact truncate_Q z k (by rw [q.maximal _ hz];have := q.half;omega)
    rwa [← hh]
  have hu (x) (hx : x ∈ l+h) : upper (id x) p.b = Path.plug P (p.seg x) := by
    rw [id,(p.segment_eq hx).2.2.2,initial_path p hb hx hy']
  have hr (x) (hx : x ∈ l+h) : route (id x) p.b = P ++ [p.seg x] := by
    rw [id,(p.segment_eq hx).1,initial_path p hb hx hy']
  have hv : Common (l+h) (fun x => StanleyM3.Path.earlier (id x) p.b) := by
    rw [hb]
    exact q.failure.common_earlier q.maximal
  have hq := local_error p P p.b_pos (f := id) (fun _ hx => p.present hx)
    (fun _ hx => p.half.trans_eq (q.maximal _ hx).symm) hu hr hv h₁ hs he
  exact fun i _ => hq i

end StanleyM3.Three

