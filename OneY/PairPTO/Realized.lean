import OneY.PairPTO.Migration
import OneY.PairPTO.Score

/-!
# Replay of a principal source payment, §5

Both tables use physical coordinates. On the target side a threshold is
read at the current row of the head. The actual payment uses the head of
the maximum old source price, even for a nonmaximal source control.
-/

namespace OneY.PairPTO.Migration

open Components

abbrev Realized (n m : Nat) (M : Price) (D : Score) (C : Nat → Nat) (T : Price)
    (active : Nat → Nat → Prop) :=
  Realization n M active C T (Score.Full D m) (Score.row D) D

variable {n m c u cap k j i p q x y z : Nat} {M : Price} {D : Score}
    {C : Nat → Nat} {T : Price} {active : Nat → Nat → Prop}

/-- A single prepared layer of the two tables. -/
structure ReplayLayer (n m : Nat) (M : Price) (D : Score) (C : Nat → Nat) (T : Price)
    (active : Nat → Nat → Prop) (c u cap k j i : Nat) : Prop where
  src : Step n M c u cap
  tgt : Score.Valid D m
  rep : Realized n m M D C T active
  ready : ∀ p, cap = p+1 → p < c → active p c
  low : i < k → cap = u
  pay : i = k → ∃ H, M c u = H+1 ∧ cap ≤ H ∧ j = Score.row D (T H c)
  high : k < i → cap = 0

namespace ReplayLayer

variable (a : ReplayLayer n m M D C T active c u cap k j i)
include a

theorem cu : C c < C u := a.rep.increasing a.src.cu a.src.un

theorem um : C u < m := (a.rep.self a.src.un).valid

theorem paid (h : i = k) : j+1 ≤ D (C c) (C u) := by
  obtain ⟨H,e,_,eq⟩ := a.pay h
  rw [eq]
  exact a.rep.edge a.src.cu a.src.un e

theorem lower_full (h : i < k) : Score.Full D m (C c) (C u) := by
  have hc := a.src.cu
  have hp := a.src.pay
  rw [a.low h] at hp
  have b := a.src.valid.bound hc a.src.un
  exact a.rep.full_semantic (Nat.le_of_lt hc) a.src.un (by omega)

theorem allowed : Score.Allowed D (C c) (C u) k j i :=
  ⟨fun h => (a.lower_full h).score, a.paid⟩

theorem after :
    Score.Valid (Score.copy D (C c) (C u) k j i) (m+(C u-C c)) :=
  a.tgt.copy a.cu a.um a.allowed

theorem slot (hx : x < n+(u-c)) : roles C c u x < m+(C u-C c) := by
  by_cases hx' : x < u
  · rw [roles_input hx']
    exact Nat.lt_of_lt_of_le (a.rep.self (Nat.lt_trans hx' a.src.un)).valid
      (Nat.le_add_right _ _)
  · rw [roles_suffix (by omega : u ≤ x)]
    exact Price.old_lt (a.rep.self (origin_bound a.src.un hx)).valid

theorem low_of_new (h : cap = u) : i < k := by
  have hcu := a.src.cu
  rcases Nat.lt_trichotomy i k with l|e|gt
  · exact l
  · obtain ⟨H,val,le,_⟩ := a.pay e
    have := a.src.valid.bound hcu a.src.un
    omega
  · have := a.high gt
    omega

theorem serve (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x) :
    Score.Full (Score.copy D (C c) (C u) k j i) (m+(C u-C c))
      (heads C T c u p x) (roles C c u x) := by
  have w := a.rep
  have ac := a.src.ticket w.registry a.ready tx
  by_cases hx : x < u
  · rw [heads_input tx.bounds.1 hx,roles_input hx]
    have f := w.serve (a.src.at_input w.toPlacement a.ready tx.bounds.1 hx tx)
    have h := w.increasing hx a.src.un
    refine ⟨f.le, Nat.lt_of_lt_of_le f.valid (Nat.le_add_right _ _), ?_⟩
    rw [Score.copy_internal h,Score.copy_internal (Nat.lt_of_le_of_lt f.le h)]
    exact f.score
  have hsx : u ≤ x := by omega
  rw [roles_suffix hsx]
  by_cases hp : c ≤ p ∧ p < u
  · obtain ⟨b,hb,xb⟩ := a.src.new_member hp.1 hp.2 tx
    obtain ⟨e,_,ef⟩ := a.src.mixed_new hp.1 hb hsx xb.symm
    have lo := a.low_of_new e
    have hl := (a.src.view w.toPlacement a.ready tx).new hp.1 hp.2
    rw [heads_new hp.1 hp.2 hsx] at hl ⊢
    rw [origin_input hp.2,read_new hp.1 hp.2 hsx] at ac
    exact a.tgt.copy_full_below a.cu a.um hl.1 hl.2 lo (a.lower_full lo).score
      (w.serve ac).score
      (w.full_semantic (origin_le hsx a.src.cu) (origin_bound a.src.un tx.bounds.2) ef)
  · have old : p < c ∨ u ≤ p := by omega
    rw [heads_old old hsx]
    rw [read_old old] at ac
    exact (w.serve ac).copy_old a.cu

theorem old_edge (hx : x < c ∨ u ≤ x) (hy : u ≤ y)
    (hxy : x < y) (hyn : y < n+(u-c))
    (he : Price.copy M c u cap x y = p+1) :
    Score.row (Score.copy D (C c) (C u) k j i) (heads C T c u p x) + 1 ≤
      Score.copy D (C c) (C u) k j i (roles C c u x) (roles C c u y) := by
  have hcu := a.src.cu
  have hy' := origin_bound a.src.un hyn
  have line : origin c u x < origin c u y := by
    rcases hx with l|g
    · rw [origin_input (Nat.lt_trans l hcu)]
      exact Nat.lt_of_lt_of_le l (origin_le hy hcu)
    · exact suffix_strict hcu g hxy
  have eq : Price.liftPrice c u (M (origin c u x) (origin c u y)) = p+1 := by
    rw [← a.src.valid.copy_old hcu (Nat.le_of_lt line) hy' (cap := cap),old_origin hcu hy]
    rcases hx with l|g
    · rw [origin_input (Nat.lt_trans l hcu),Price.old_of_lt l]
      exact he
    · rw [old_origin hcu g]
      exact he
  obtain ⟨edge,ho⟩ := lift_eq hcu eq
  have w := a.rep
  have act := w.registry.cover (edge_ticket a.src.valid.laws line hy' edge).1
  have role : roles C c u x = Price.old (C c) (C u) (C (origin c u x)) := by
    rcases hx with l|g
    · rw [roles_input (Nat.lt_trans l hcu),origin_input (Nat.lt_trans l hcu),
        Price.old_of_lt (w.increasing l (Nat.lt_trans hcu a.src.un))]
    · exact roles_suffix g
  have head : heads C T c u p x =
      Price.old (C c) (C u) (T (origin c u p) (origin c u x)) := by
    rcases hx with l|g
    · have b := a.src.after.bound hxy hyn
      have lt := Nat.lt_trans l hcu
      rw [heads_input (by omega : p ≤ x) lt,origin_input (by omega : p < u),origin_input lt]
      rw [origin_input (by omega : p < u),origin_input lt] at act
      rw [Price.old_of_lt (Nat.lt_of_le_of_lt (w.upper act)
        (w.increasing l (Nat.lt_trans hcu a.src.un)))]
    · exact heads_old ho g
  have edge' := w.edge line hy' edge
  have f := w.serve act
  have hb := Nat.lt_of_le_of_lt f.le f.valid
  rw [a.tgt.row hb] at edge'
  rw [head,role,roles_suffix hy,a.after.row (Price.old_lt hb)]
  exact a.tgt.copy_read a.cu (Nat.le_of_lt (w.increasing line hy')) f edge'

theorem new_edge (hp : c ≤ p) (hc : c ≤ x) (hx : x < u) (hy : u ≤ y)
    (hyn : y < n+(u-c)) (he : Price.copy M c u cap x y = p+1) :
    Score.row (Score.copy D (C c) (C u) k j i) (heads C T c u p x) + 1 ≤
      Score.copy D (C c) (C u) k j i (roles C c u x) (roles C c u y) := by
  have w := a.rep
  have hxy : x < y := by omega
  have b := a.src.after.bound hxy hyn
  have hpx : p ≤ x := by omega
  obtain ⟨ec,xu,ef⟩ := a.src.cross_new hp hpx hx hy hyn (Nat.le_of_eq he.symm)
  have lo := a.low_of_new ec
  have act := a.src.exact_edge w.registry a.ready hxy hyn he
  rw [origin_input (Nat.lt_of_le_of_lt hpx hx),read_input hx] at act
  have hxu := w.increasing hx a.src.un
  have hb := Nat.lt_of_le_of_lt (w.upper act) hxu
  have hy' := origin_bound a.src.un hyn
  have hcy := origin_le hy a.src.cu
  have f := w.full_semantic hcy hy' ef
  have l := mono_C w.increasing hc (Nat.lt_trans hx a.src.un)
  rw [heads_input hpx hx,roles_input hx,roles_suffix hy,
    a.tgt.copy_below a.cu a.um l hxu f.le lo,
    (Score.updated_full f).score,a.tgt.updated_cut a.cu a.um lo (a.lower_full lo).score,
    Nat.min_eq_left (Nat.le_of_lt (a.tgt.strict hxu a.um))]
  unfold Score.row
  rw [Score.copy_internal hb]
  have val : p+1 ≤ M x u := by
    rw [Step.crossing hc hx hy] at he
    omega
  exact w.read a.src.valid.laws act (.refl hpx (Nat.lt_trans hx a.src.un))
    (Nat.le_of_lt hx) a.src.un val

theorem low_edge (hp : p < c) (hc : c ≤ x) (hx : x < u) (hy : u ≤ y)
    (hyn : y < n+(u-c)) (he : Price.copy M c u cap x y = p+1) :
    Score.row (Score.copy D (C c) (C u) k j i) (heads C T c u p x) + 1 ≤
      Score.copy D (C c) (C u) k j i (roles C c u x) (roles C c u y) := by
  have w := a.rep
  have hxy : x < y := by omega
  have hpx : p ≤ x := by omega
  obtain ⟨xc,cy⟩ := a.src.cross_low hp hc hx hy hyn (Nat.le_of_eq he.symm)
  have act := a.src.exact_edge w.registry a.ready hxy hyn he
  rw [origin_input (Nat.lt_of_le_of_lt hpx hx),read_input hx] at act
  have hxu := w.increasing hx a.src.un
  have hb := Nat.lt_of_le_of_lt (w.upper act) hxu
  have hy' := origin_bound a.src.un hyn
  have hcy := origin_le hy a.src.cu
  have l := mono_C w.increasing hc (Nat.lt_trans hx a.src.un)
  rw [heads_input hpx hx,roles_input hx,roles_suffix hy,
    Score.copy_cross a.cu l hxu (mono_C w.increasing hcy hy')]
  unfold Score.row
  rw [Score.copy_internal hb]
  change Score.row D (T p x) + 1 ≤ _
  rw [Step.crossing hc hx hy] at he
  have hpc : p+1 ≤ M c (origin c u y) := by
    unfold Price.liftPrice at he
    split at he <;> omega
  have l₁ := w.read a.src.valid.laws act (.refl hpx (Nat.lt_trans hx a.src.un))
    (Nat.le_of_lt hx) a.src.un (show p+1 ≤ M x u by omega)
  have l₂ := w.read a.src.valid.laws act xc hcy hy' hpc
  have l₃ : Score.row D (T p x) + 1 ≤ Score.cap D (C u) k j i := by
    rcases Nat.lt_trichotomy i k with lo | eq | gt
    · have b := a.tgt.strict hxu a.um
      rw [Score.cap,if_pos lo]
      omega
    · obtain ⟨H,e,le,ej⟩ := a.pay eq
      have hc' := Nat.lt_trans a.src.cu a.src.un
      have hi := (edge_ticket a.src.valid.laws a.src.cu a.src.un e).1
      have rows := w.row_lt act (w.registry.cover hi) (by omega : p < H)
        xc (.refl hi.bounds.1 hc')
      rw [Score.cap, if_neg (by omega : ¬ i < k), if_pos eq, ej]
      exact rows
    · have := a.high gt
      omega
  have l₄ := Nat.le_trans l₂ (Score.updated_ge (c := C c) (u := C u) (k := k) (i := i))
  unfold Score.seam
  omega

theorem edge (hxy : x < y) (hyn : y < n+(u-c))
    (he : Price.copy M c u cap x y = p+1) :
    Score.row (Score.copy D (C c) (C u) k j i) (heads C T c u p x) + 1 ≤
      Score.copy D (C c) (C u) k j i (roles C c u x) (roles C c u y) := by
  by_cases hy : y < u
  · have hx := Nat.lt_trans hxy hy
    have b := a.src.after.bound hxy hyn
    have hpx : p ≤ x := by omega
    have hy' := Nat.lt_trans hy a.src.un
    rw [Price.copy_internal hy] at he
    have w := a.rep
    have act := w.registry.cover (edge_ticket a.src.valid.laws hxy hy' he).1
    have lt := Nat.lt_of_le_of_lt (w.upper act) (w.increasing hx a.src.un)
    rw [heads_input hpx hx,roles_input hx,roles_input hy,Score.copy_internal (w.increasing hy a.src.un)]
    unfold Score.row
    rw [Score.copy_internal lt]
    exact w.edge hxy hy' he
  by_cases ho : x < c ∨ u ≤ x
  · exact a.old_edge ho (by omega) hxy hyn he
  by_cases hp : p < c
  · exact a.low_edge hp (by omega) (by omega) (by omega) hyn he
  · exact a.new_edge (by omega) (by omega) (by omega) (by omega) hyn he

theorem realized :
    Realized (n+(u-c)) (m+(C u-C c)) (Price.copy M c u cap)
      (Score.copy D (C c) (C u) k j i) (roles C c u) (heads C T c u)
      (Ticket (n+(u-c)) (Price.copy M c u cap)) :=
  ⟨a.src.placement a.rep.toPlacement a.ready, fun tx => a.serve tx,
    a.after.strict_rows, fun hx => Score.Full.refl (a.slot hx),
    fun hx => Nat.le_of_eq (a.after.row (a.slot hx)),fun l b e => a.edge l b e⟩

end ReplayLayer

def payRow (M : Prices) (D : Scores) (T : Prices) (c u k : Nat) : Nat :=
  Score.row (D (k+1)) (T k (M k c u - 1) c)

variable {r s θ : Nat} {B V : Prices} {E : Scores} {A : Nat → Nat → Nat → Prop}

theorem cap_ready (hcu : c < u) (ready : ∀ p, θ = p+1 → A k p c) :
    ∀ p, Prices.cap k θ u i = p+1 → p < c → A i p c := by
  intro p e hp
  unfold Prices.cap at e
  split at e
  · omega
  split at e
  · next eq => subst i; exact ready p e
  · omega

theorem replay_layer (src : B.Valid r n) (tgt : E.Valid s m) (hrs : r < s)
    (rep : ∀ {i}, i < r → Realized n m (B i) (E (i+1)) C (V i) (A i))
    (hcu : c < u) (hun : u < n) (hkr : k < r)
    (hpay : θ+1 ≤ B k c u) (ready : ∀ p, θ = p+1 → A k p c)
    (hi : i < r) :
    ReplayLayer n m (B i) (E (i+1)) C (V i) (A i) c u (Prices.cap k θ u i)
      (k+1) (payRow B E V c u k) (i+1) := by
  refine ⟨from_payment src hcu hun hkr hpay hi,tgt.layer (by omega),rep hi,
    cap_ready hcu ready, ?_,?_,?_⟩
  · intro lo
    rw [Prices.cap,if_pos (by omega : i < k)]
  · intro eq
    have e : i = k := by omega
    subst i
    simp only [Prices.cap,Nat.lt_irrefl,↓reduceIte]
    exact ⟨B k c u - 1, by omega, by omega,rfl⟩
  · intro gt
    simp only [Prices.cap,if_neg (by omega : ¬ i < k),if_neg (by omega : ¬ i = k)]

theorem replay_all {M T : Prices} {D : Scores}
    (src : M.Valid r n) (tgt : D.Valid s m) (hrs : r < s)
    (rep : ∀ {i}, i < r → Realized n m (M i) (D (i+1)) C (T i) (A i))
    (hcu : c < u) (hun : u < n) (hkr : k < r)
    (hpay : θ+1 ≤ M k c u) (ready : ∀ p, θ = p+1 → A k p c) :
    let j := payRow M D T c u k
    j + 1 ≤ D (k+1) (C c) (C u) ∧
    ∀ {i}, i < r →
      Realized (n+(u-c)) (m+(C u-C c)) (Prices.copy M c u k θ i)
        (Scores.copy D (C c) (C u) (k+1) j (i+1))
        (roles C c u) (heads C (T i) c u)
        (Ticket (n+(u-c)) (Prices.copy M c u k θ i)) := by
  have h := fun {i} (hi : i < r) => replay_layer src tgt hrs rep hcu hun hkr hpay ready hi
  exact ⟨(h hkr).paid rfl,fun hi => (h hi).realized⟩

end OneY.PairPTO.Migration
