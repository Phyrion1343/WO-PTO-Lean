import OneY.PairPTO.Threshold
import OneY.PairPTO.Components

/-!
# Component transport through a full-input copy (§4)

All indices are physical positions. The new batch occupies [c,u).
For a price in this interval, an old suffix member is read at the original
upper endpoint u. Every other member is read at its original position.
-/

namespace OneY.PairPTO

open Components

theorem Price.Valid.laws {n : Nat} {M : Price} (h : Price.Valid M n) : Laws n M :=
  ⟨h.bound,h.same⟩

namespace Migration

/-- Collapse the old suffix by the width of the new batch. -/
def origin (c u x : Nat) : Nat := if x < u then x else x - (u-c)

/-- For a newly created price the origin of the old side is the endpoint. -/
def read (c u p x : Nat) : Nat :=
  if c ≤ p ∧ p < u ∧ u ≤ x then u else origin c u x

structure Step (n : Nat) (M : Price) (c u cap : Nat) : Prop where
  valid : Price.Valid M n
  cu : c < u
  un : u < n
  pay : min cap (c+1) ≤ M c u
  kind : cap ≤ c ∨ cap = u

variable {n c u cap p q x y z : Nat} {M : Price}

theorem from_payment {A : Prices} {r k θ i : Nat} (h : A.Valid r n)
    (hcu : c < u) (hun : u < n) (hkr : k < r) (hpay : θ + 1 ≤ A k c u) (hi : i < r) :
    Step n (A i) c u (Prices.cap k θ u i) := by
  refine ⟨h.layer hi, hcu, hun, h.cutoff hcu hun hkr hpay i, ?_⟩
  have := (h.layer hkr).bound hcu hun
  unfold Prices.cap
  split
  · exact .inr rfl
  split <;> omega

theorem origin_input (hx : x < u) : origin c u x = x := by
  simp only [origin,if_pos hx]

theorem origin_suffix (hx : u ≤ x) : origin c u x = x - (u-c) := by
  simp only [origin,if_neg (Nat.not_lt.mpr hx)]

theorem read_input (hx : x < u) : read c u p x = x := by
  unfold read
  rw [if_neg (by omega),origin_input hx]

theorem read_new (hp : c ≤ p) (hp' : p < u) (hx : u ≤ x) :
    read c u p x = u := if_pos ⟨hp,hp',hx⟩

theorem read_old (hp : p < c ∨ u ≤ p) : read c u p x = origin c u x := by
  unfold read
  split <;> omega

theorem origin_old (hcu : c < u) : origin c u (Price.old c u x) = x := by
  unfold origin Price.old
  repeat' split <;> try omega

theorem old_origin (hcu : c < u) (hx : u ≤ x) :
    Price.old c u (origin c u x) = x := by
  rw [origin_suffix hx,Price.old_of_ge (by omega : c ≤ x - (u-c))]
  omega

theorem origin_bound (hu : u < n) (hx : x < n+(u-c)) : origin c u x < n := by
  unfold origin
  split <;> omega

theorem origin_le (hx : u ≤ x) (hcu : c < u) : c ≤ origin c u x := by
  rw [origin_suffix hx]
  omega

theorem suffix_strict (hcu : c < u) (hx : u ≤ x) (hxy : x < y) :
    origin c u x < origin c u y := by
  rw [origin_suffix hx,origin_suffix (by omega : u ≤ y)]
  omega

theorem lift_eq (hcu : c < u) (eq : Price.liftPrice c u z = p+1) :
    z = origin c u p + 1 ∧ (p < c ∨ u ≤ p) := by
  unfold Price.liftPrice at eq
  unfold origin
  split at eq <;> split <;> omega

theorem lift_le (hcu : c < u) (h : p+1 ≤ Price.liftPrice c u z) :
    (if c ≤ p ∧ p < u then c else origin c u p) + 1 ≤ z := by
  unfold Price.liftPrice at h
  unfold origin
  split at h <;> split <;> try omega
  all_goals split <;> omega

namespace Step

variable (s : Step n M c u cap)

include s

theorem after : Price.Valid (Price.copy M c u cap) (n+(u-c)) :=
  s.valid.copy s.cu s.un s.pay

theorem suffix (hx : u ≤ x) (hxy : x < y) (hy : y < n+(u-c)) :
    Price.copy M c u cap x y =
      Price.liftPrice c u (M (origin c u x) (origin c u y)) := by
  have h₁ := s.valid.copy_old (cap := cap) s.cu
    (Nat.le_of_lt (suffix_strict s.cu hx hxy)) (origin_bound s.un hy)
  rw [old_origin s.cu hx,old_origin s.cu (Nat.le_trans hx (Nat.le_of_lt hxy))] at h₁
  exact h₁

omit s in
theorem frozen (hx : x < c) (hy : u ≤ y) :
    Price.copy M c u cap x y = M x (origin c u y) := by
  simp only [Price.copy,if_neg (Nat.not_lt.mpr hy),if_pos hx,origin_suffix hy]

omit s in
theorem crossing (hc : c ≤ x) (hx : x < u) (hy : u ≤ y) :
    Price.copy M c u cap x y =
      min (min cap (M x u)) (Price.liftPrice c u (M c (origin c u y))) := by
  simp only [Price.copy,if_neg (Nat.not_lt.mpr hy),if_neg (Nat.not_lt.mpr hc),
    if_pos hx,Price.seam,origin_suffix hy]

theorem cross_low (hp : p < c) (hc : c ≤ x) (hx : x < u)
    (hy : u ≤ y) (hyn : y < n+(u-c)) (he : p+1 ≤ Price.copy M c u cap x y) :
    Connected n M p x c ∧ Connected n M p c (origin c u y) := by
  rw [crossing hc hx hy] at he
  have hcu := s.cu
  have pay := s.pay
  have hy' := origin_bound s.un hyn
  have hcy := origin_le hy hcu
  have hprice : p+1 ≤ M c (origin c u y) := by
    unfold Price.liftPrice at he
    split at he <;> omega
  refine ⟨(Connected.edge (by omega) hx s.un (by omega)).trans
    (Connected.edge (by omega) hcu s.un (by omega)).symm, ?_⟩
  exact Above.connected ⟨by omega,hcy,hy',fun _ => hprice⟩

theorem cross_new (hp : c ≤ p) (hpx : p ≤ x) (hx : x < u)
    (hy : u ≤ y) (hyn : y < n+(u-c)) (he : p+1 ≤ Price.copy M c u cap x y) :
    cap = u ∧ Connected n M p x u ∧ M c (origin c u y) = c+1 := by
  rw [crossing (by omega) hx hy] at he
  have kind := s.kind
  have b := s.valid.bound_le (origin_le hy s.cu) (origin_bound s.un hyn)
  refine ⟨by omega,.edge hpx hx s.un (by omega),?_⟩
  unfold Price.liftPrice at he
  split at he <;> omega

theorem project_edge (hp : p ≤ x) (hxy : x < y) (hy : y < n+(u-c))
    (he : p+1 ≤ Price.copy M c u cap x y) :
    Connected n M (origin c u p) (read c u p x) (read c u p y) := by
  have hcu := s.cu
  by_cases hyu : y < u
  · rw [read_input hyu,read_input (by omega : x < u),origin_input (by omega : p < u)]
    rw [Price.copy_internal hyu] at he
    exact .edge hp hxy (Nat.lt_trans hyu s.un) he
  have hsy : u ≤ y := by omega
  have hy' := origin_bound s.un hy
  by_cases hxu : x < u
  · rw [read_input hxu,origin_input (by omega : p < u)]
    by_cases hpc : p < c
    · rw [read_old (.inl hpc)]
      by_cases hxc : x < c
      · rw [frozen hxc hsy] at he
        have := origin_le hsy hcu
        exact .edge hp (by omega) hy' he
      · obtain ⟨xc,cy⟩ := s.cross_low hpc (by omega) hxu hsy hy he
        exact xc.trans cy
    · rw [read_new (by omega : c ≤ p) (by omega) hsy]
      exact (s.cross_new (by omega) hp hxu hsy hy he).2.1
  rw [s.suffix (by omega) hxy hy] at he
  by_cases hpn : c ≤ p ∧ p < u
  · rw [read_new hpn.1 hpn.2 (by omega), read_new hpn.1 hpn.2 hsy, origin_input hpn.2]
    exact .refl (Nat.le_of_lt hpn.2) s.un
  have old : p < c ∨ u ≤ p := by omega
  rw [read_old old, read_old old]
  have lt := suffix_strict hcu (by omega) hxy
  have hl := lift_le hcu he
  rw [if_neg hpn] at hl
  have := s.valid.bound lt hy'
  exact .edge (by omega) lt hy' hl

theorem project (h : Connected (n+(u-c)) (Price.copy M c u cap) p x y) :
    Connected n M (origin c u p) (read c u p x) (read c u p y) := by
  induction h with
  | @refl x hp hn =>
    have hcu := s.cu
    have hu := s.un
    apply Connected.refl
    · unfold read origin
      repeat' split <;> try omega
    · unfold read origin
      repeat' split <;> try omega
  | edge hp hxy hy he => exact s.project_edge hp hxy hy he
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- An old price at or to the right of the cut has no new members.
The forward implication is immediate from the numerical bound on prices. -/
theorem old_map (h : Connected n M p x y) :
    Connected (n+(u-c)) (Price.copy M c u cap)
      (Price.old c u p) (Price.old c u x) (Price.old c u y) := by
  induction h with
  | refl hp hn =>
    apply Connected.refl _ (Price.old_lt hn)
    unfold Price.old
    split <;> split <;> omega
  | edge hp hxy hy he =>
    apply Connected.edge _ (Price.old_strict hxy) (Price.old_lt hy)
      (s.valid.preserve s.cu (Nat.le_of_lt hxy) hy he)
    unfold Price.old
    split <;> split <;> omega
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem old_component :
    Connected (n+(u-c)) (Price.copy M c u cap)
      (Price.old c u p) (Price.old c u x) (Price.old c u y) ↔ Connected n M p x y := by
  refine ⟨fun h => ?_,s.old_map⟩
  have l : Price.old c u p < c ∨ u ≤ Price.old c u p := by
    have := s.cu
    unfold Price.old
    split <;> omega
  have h' := s.project h
  rw [read_old l,read_old l,origin_old s.cu,origin_old s.cu,origin_old s.cu] at h'
  exact h'

theorem mixed_low (hp : p < c) (hx : x < u) (hy : u ≤ y)
    (h : Connected (n+(u-c)) (Price.copy M c u cap) p x y) :
    ∃ a, a ≤ c ∧ Connected n M p x a := by
  obtain ⟨a,ax,ay⟩ := h.common s.after.laws
  have ha := Nat.lt_of_le_of_lt ax.le hx
  have xa := s.project ax.connected.symm
  rw [read_input hx,read_input ha,origin_input (Nat.lt_trans hp s.cu)] at xa
  by_cases hac : a ≤ c
  · exact ⟨a,hac,xa⟩
  have e := s.cross_low hp (by omega) ha hy ay.valid (ay.strict (by omega))
  exact ⟨c,Nat.le_refl _,xa.trans e.1⟩

/-- When a new price joins the suffix, the old side is entered at full
price c. The input member lies in the component of the upper endpoint. -/
theorem mixed_new (hp : c ≤ p) (hx : x < u) (hy : u ≤ y)
    (h : Connected (n+(u-c)) (Price.copy M c u cap) p x y) :
    cap = u ∧ Connected n M p x u ∧ M c (origin c u y) = c+1 := by
  obtain ⟨a,ax,ay⟩ := h.common s.after.laws
  have ha := Nat.lt_of_le_of_lt ax.le hx
  have xa := s.project ax.connected.symm
  rw [read_input hx,read_input ha,origin_input (Nat.lt_of_le_of_lt ax.price ha)] at xa
  obtain ⟨full,au,cy⟩ := s.cross_new hp ax.price ha hy ay.valid (ay.strict (by omega))
  exact ⟨full,xa.trans au,cy⟩

/-- The entire old side of a component meeting the new batch at new price p
is exactly the old threshold-c component of c. -/
theorem mixed_suffix_iff (hp : c ≤ p) (hx : x < u) (hy : u ≤ y)
    (h : Connected (n+(u-c)) (Price.copy M c u cap) p x y)
    (hz : u ≤ z) :
    Connected (n+(u-c)) (Price.copy M c u cap) p x z ↔
      Connected n M c c (origin c u z) := by
  have hp' := Nat.lt_of_le_of_lt h.bounds.1 hx
  have start : ∀ w, u ≤ w → Connected (n+(u-c)) (Price.copy M c u cap) p x w →
      Connected n M c c (origin c u w) := by
    intro w hw h'
    have e := (s.mixed_new hp hx hw h').2.2
    exact Above.connected ⟨Nat.le_refl _, origin_le hw s.cu,
      origin_bound s.un h'.bounds.2.2.2, fun _ => Nat.le_of_eq e.symm⟩
  refine ⟨start z hz,fun h' => ?_⟩
  have q := s.old_map ((start y hy h).symm.trans h')
  rw [old_origin s.cu hy,old_origin s.cu hz,Price.old_cut s.cu] at q
  exact h.trans (q.weaken (Nat.le_of_lt hp'))

/-- All old strict maxima and, at most, the newly issued predecessor ticket
suffice for the new table. -/
theorem exact_edge {active : Nat → Nat → Prop} (reg : Registry n M active)
    (ready : ∀ p, cap = p+1 → p < c → active p c)
    (hxy : x < y) (hyn : y < n+(u-c))
    (he : Price.copy M c u cap x y = p+1) :
    active (origin c u p) (read c u p x) := by
  have hcu := s.cu
  have b := s.after.bound hxy hyn
  have hp : p ≤ x := by omega
  by_cases hy : y < u
  · rw [read_input (by omega : x < u),origin_input (by omega : p < u)]
    rw [Price.copy_internal hy] at he
    exact reg.cover (edge_ticket s.valid.laws hxy (Nat.lt_trans hy s.un) he).1
  have hsy : u ≤ y := by omega
  have hy' := origin_bound s.un hyn
  have hcy := origin_le hsy hcu
  by_cases hx : x < u
  · rw [read_input hx,origin_input (by omega : p < u)]
    by_cases hxc : x < c
    · rw [frozen hxc hsy] at he
      exact reg.cover (edge_ticket s.valid.laws (by omega) hy' he).1
    by_cases hpc : p < c
    · obtain ⟨xc,_⟩ := s.cross_low hpc (by omega) hx hsy hyn (Nat.le_of_eq he.symm)
      rw [crossing (by omega : c ≤ x) hx hsy] at he
      by_cases h₁ : cap = p+1
      · exact reg.move (ready p h₁ hpc) xc.symm
      by_cases h₂ : M x u = p+1
      · exact reg.cover (edge_ticket s.valid.laws hx s.un h₂).1
      have eq : Price.liftPrice c u (M c (origin c u y)) = p+1 := by omega
      have h₃ := (lift_eq hcu eq).1
      rw [origin_input (by omega : p < u)] at h₃
      have hlt : c < origin c u y := by
        rcases Nat.eq_or_lt_of_le hcy with e | l
        · rw [← e, s.valid.diag (Nat.lt_trans hcu s.un)] at h₃
          omega
        · exact l
      exact reg.move (reg.cover (edge_ticket s.valid.laws hlt hy' h₃).1) xc.symm
    · obtain ⟨eq,_,ey⟩ := s.cross_new (by omega) hp hx hsy hyn (Nat.le_of_eq he.symm)
      rw [crossing (by omega : c ≤ x) hx hsy,eq,ey,Price.liftPrice_succ,Price.old_cut hcu] at he
      have bx := s.valid.bound hx s.un
      exact reg.cover (edge_ticket s.valid.laws hx s.un (p := p) (by omega)).1
  · rw [s.suffix (by omega) hxy hyn] at he
    obtain ⟨eq,old⟩ := lift_eq hcu he
    rw [read_old old]
    exact reg.cover (edge_ticket s.valid.laws (suffix_strict hcu (by omega) hxy) hy' eq).1

theorem ticket {active : Nat → Nat → Prop} (reg : Registry n M active)
    (ready : ∀ p, cap = p+1 → p < c → active p c)
    (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x) :
    active (origin c u p) (read c u p x) := by
  obtain ⟨a,b,xa,hab,hb,eq⟩ := tx
  exact reg.move (s.exact_edge reg ready hab hb eq) (s.project xa.symm)

theorem new_member (hp : c ≤ p) (hp' : p < u)
    (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x) :
    ∃ a, a < u ∧ Connected (n+(u-c)) (Price.copy M c u cap) p x a := by
  obtain ⟨a,b,xa,hab,hb,eq⟩ := tx
  refine ⟨a,?_,xa⟩
  by_cases ha : a < u
  · exact ha
  rw [s.suffix (by omega) hab hb] at eq
  have := (lift_eq s.cu eq).2
  omega

theorem new_ticket_exact (hp : c ≤ p) (hp' : p < u)
    (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x) :
    Ticket n M p (read c u p x) := by
  obtain ⟨a,b,xa,hab,hb,eq⟩ := tx
  have ha : a < u := by
    by_cases ha : a < u
    · exact ha
    rw [s.suffix (by omega) hab hb] at eq
    have := (lift_eq s.cu eq).2
    omega
  have xa' := s.project xa
  rw [origin_input hp', read_input ha] at xa'
  by_cases hbu : b < u
  · rw [Price.copy_internal hbu] at eq
    exact ⟨a,b,xa',hab,Nat.lt_trans hbu s.un,eq⟩
  obtain ⟨e,_,ey⟩ := s.cross_new hp xa.bounds.2.2.1 ha (by omega) hb (Nat.le_of_eq eq.symm)
  rw [crossing (Nat.le_trans hp xa.bounds.2.2.1) ha (by omega : u ≤ b),
    e,ey,Price.liftPrice_succ,Price.old_cut s.cu] at eq
  have := s.valid.bound ha s.un
  exact ⟨a,u,xa',ha,s.un,by omega⟩

theorem high_ticket_iff (hp : c ≤ p) :
    Ticket (n+(u-c)) (Price.copy M c u cap) (Price.old c u p) (Price.old c u x) ↔
      Ticket n M p x := by
  have hcu := s.cu
  have hold : u ≤ Price.old c u p := by rw [Price.old_of_ge hp]; omega
  constructor
  · rintro ⟨a,b,xa,hab,hb,he⟩
    have ha := Nat.le_trans hold xa.bounds.2.2.1
    have line := s.project xa
    rw [read_old (.inr hold),read_old (.inr hold),origin_old hcu,origin_old hcu] at line
    rw [s.suffix ha hab hb] at he
    have e := (lift_eq hcu he).1
    rw [origin_old hcu] at e
    exact ⟨_,_,line,suffix_strict hcu ha hab,origin_bound s.un hb,e⟩
  · rintro ⟨a,b,xa,hab,hb,he⟩
    refine ⟨_, _, s.old_map xa,Price.old_strict hab,Price.old_lt hb,?_⟩
    rw [s.valid.copy_old hcu (Nat.le_of_lt hab) hb, he, Price.liftPrice_succ]

theorem input_map (h : Connected n M p x y) (hx : x < u) (hy : y < u) :
    Connected (n+(u-c)) (Price.copy M c u cap) p x y := by
  obtain ⟨a,ax,ay⟩ := h.common s.valid.laws
  have one : ∀ z, z < u → Above n M p a z →
      Connected (n+(u-c)) (Price.copy M c u cap) p a z := by
    intro z hz az
    refine Above.connected ⟨az.price,az.le,Nat.lt_of_lt_of_le az.valid (Nat.le_add_right _ _),?_⟩
    intro l
    rw [Price.copy_internal hz]
    exact az.strict l
  exact (one x hx ax).symm.trans (one y hy ay)

/-- A semantic representative remains in the new component. For a
new price meeting the old side, take a new member as intermediate. -/
theorem semantic_map (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x)
    (h : Connected n M (origin c u p) (read c u p x) (origin c u p)) :
    Connected (n+(u-c)) (Price.copy M c u cap) p x p := by
  by_cases hx : x < u
  · have hp := Nat.lt_of_le_of_lt tx.bounds.1 hx
    rw [read_input hx,origin_input hp] at h
    exact s.input_map h hx hp
  by_cases hp : c ≤ p ∧ p < u
  · obtain ⟨a,ha,xa⟩ := s.new_member hp.1 hp.2 tx
    have ap := (s.project xa.symm).trans h
    rw [read_input ha,origin_input hp.2] at ap
    exact xa.trans (s.input_map ap ha hp.2)
  have hpo : p < c ∨ u ≤ p := by omega
  rw [read_old hpo] at h
  have th := s.old_map h
  rw [old_origin s.cu (by omega : u ≤ x)] at th
  rcases hpo with low | high
  · rw [origin_input (Nat.lt_trans low s.cu),Price.old_of_lt low] at th
    exact th
  · rw [old_origin s.cu high] at th
    exact th

end Step

/-- A semantic role is copied with its entire input or shifted with the
old suffix. -/
def roles (C : Nat → Nat) (c u x : Nat) : Nat :=
  if x < u then C x else Price.old (C c) (C u) (C (origin c u x))

/-- New-price components read their head in the copied input even if
the queried member is old. An old low head serving both sides is frozen. -/
def heads (C : Nat → Nat) (T : Price) (c u p x : Nat) : Nat :=
  let h := T (origin c u p) (read c u p x)
  if x < u ∨ (c ≤ p ∧ p < u) then h else Price.old (C c) (C u) h

variable {C : Nat → Nat} {T : Price} {active : Nat → Nat → Prop}

theorem roles_input (hx : x < u) : roles C c u x = C x := if_pos hx

theorem roles_suffix (hx : u ≤ x) :
    roles C c u x = Price.old (C c) (C u) (C (origin c u x)) :=
  if_neg (Nat.not_lt.mpr hx)

theorem heads_input (hp : p ≤ x) (hx : x < u) :
    heads C T c u p x = T p x := by
  simp only [heads,if_pos (Or.inl hx : x < u ∨ c ≤ p ∧ p < u),read_input hx,
    origin_input (Nat.lt_of_le_of_lt hp hx)]

theorem heads_new (hp : c ≤ p) (hp' : p < u) (hx : u ≤ x) :
    heads C T c u p x = T p u := by
  simp only [heads,if_pos (Or.inr ⟨hp,hp'⟩ : x < u ∨ c ≤ p ∧ p < u),
    read_new hp hp' hx,origin_input hp']

theorem heads_old (hp : p < c ∨ u ≤ p) (hx : u ≤ x) :
    heads C T c u p x =
      Price.old (C c) (C u) (T (origin c u p) (origin c u x)) := by
  simp only [heads,if_neg (show ¬(x < u ∨ c ≤ p ∧ p < u) by omega),read_old hp]

theorem mono_C (h : ∀ {x y}, x < y → y < n → C x < C y)
    (hxy : x ≤ y) (hy : y < n) : C x ≤ C y := by
  rcases Nat.eq_or_lt_of_le hxy with rfl|l
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (h l hy)

theorem mono_old (hxy : x ≤ y) : Price.old c u x ≤ Price.old c u y := by
  unfold Price.old
  split <;> split <;> omega

theorem old_up (c u x : Nat) : x ≤ Price.old c u x := by
  unfold Price.old
  split <;> omega

theorem role_ge (hcu : c < u) (hu : u < n)
    (inc : ∀ {x y}, x < y → y < n → C x < C y) (hx : u ≤ x) (hn : x < n+(u-c)) :
    C u ≤ roles C c u x := by
  rw [roles_suffix hx]
  have h := mono_old (c := C c) (u := C u)
    (mono_C inc (origin_le hx hcu) (origin_bound hu hn))
  rw [Price.old_cut (inc hcu hu)] at h
  exact h

theorem roles_inc (hcu : c < u) (hu : u < n)
    (inc : ∀ {x y}, x < y → y < n → C x < C y) (hxy : x < y) (hy : y < n+(u-c)) :
    roles C c u x < roles C c u y := by
  by_cases hyu : y < u
  · rw [roles_input hyu,roles_input (Nat.lt_trans hxy hyu)]
    exact inc hxy (Nat.lt_trans hyu hu)
  by_cases hxu : x < u
  · rw [roles_input hxu]
    exact Nat.lt_of_lt_of_le (inc hxu hu) (role_ge hcu hu inc (by omega) hy)
  · rw [roles_suffix (by omega : u ≤ x),roles_suffix (by omega : u ≤ y)]
    exact Price.old_strict (inc (suffix_strict hcu (by omega) hxy) (origin_bound hu hy))

/-- A head or role has the appropriate identity, and its inverse image
is recovered mechanically by collapsing the physical batch. -/
structure View (C : Nat → Nat) (c u p v w : Nat) : Prop where
  origin_eq : origin (C c) (C u) v = w
  moved : (C c ≤ v ∧ v < C u) → p < u
  large : u ≤ p → C u ≤ v
  new : c ≤ p → p < u → C c ≤ v ∧ v < C u

theorem view_input (p : Nat) (hpu : p < u) (hv : x < C u) (hc : c ≤ p → C c ≤ x) :
    View C c u p x x :=
  ⟨origin_input hv,fun _ => hpu,fun h => False.elim (Nat.not_le_of_lt hpu h),
    fun h _ => ⟨hc h,hv⟩⟩

theorem view_old (hcu : C c < C u) (hp : p < c ∨ u ≤ p)
    (hv : u ≤ p → C c ≤ x) : View C c u p (Price.old (C c) (C u) x) x := by
  refine ⟨origin_old hcu,?_,?_,by omega⟩
  · unfold Price.old
    split <;> omega
  · intro l
    rw [Price.old_of_ge (hv l)]
    omega

theorem view_roles (hcu : c < u) (hu : u < n)
    (inc : ∀ {x y}, x < y → y < n → C x < C y) (hp : p < n+(u-c)) :
    View C c u p (roles C c u p) (C (origin c u p)) := by
  by_cases h : p < u
  · rw [roles_input h,origin_input h]
    exact view_input _ h (inc h hu) (fun hc => mono_C inc hc (Nat.lt_trans h hu))
  · rw [roles_suffix (by omega : u ≤ p)]
    exact view_old (inc hcu hu) (.inr (by omega))
      (fun l => mono_C inc (origin_le l hcu) (origin_bound hu hp))

theorem View.equal {v w w' : Nat} (a : View C c u p v w)
    (b : View C c u q v w') (hcu : c < u)
    (eq : w = w' → origin c u p = origin c u q) : p = q := by
  have e := eq (a.origin_eq.symm.trans b.origin_eq)
  by_cases hnew : C c ≤ v ∧ v < C u
  · rw [origin_input (a.moved hnew),origin_input (b.moved hnew)] at e
    exact e
  have ap := a.new
  have bq := b.new
  unfold origin at e
  split at e <;> split at e <;> omega

namespace Step

variable (s : Step n M c u cap) (pos : Placement n M active C T)
  (ready : ∀ p, cap = p+1 → p < c → active p c)

include s pos

theorem frozen_low (hp : p < c) (hx : x < u) (hy : u ≤ y)
    (h : Connected (n+(u-c)) (Price.copy M c u cap) p x y) (tx : active p x) :
    T p x < C c := by
  obtain ⟨a,ha,xa⟩ := s.mixed_low hp hx hy h
  have hc := Nat.lt_trans s.cu s.un
  have upper := pos.upper (pos.registry.move tx xa)
  have base := Nat.le_trans upper (mono_C pos.increasing ha hc)
  rw [← pos.constant tx xa] at base
  rcases Nat.eq_or_lt_of_le base with e | l
  · have := (pos.semantic tx hc e).1
    omega
  · exact l

include ready

theorem at_input (hp : p ≤ x) (hx : x < u)
    (t : Ticket (n+(u-c)) (Price.copy M c u cap) p x) : active p x := by
  have a := s.ticket pos.registry ready t
  rw [origin_input (Nat.lt_of_le_of_lt hp hx),read_input hx] at a
  exact a

theorem mixed_constant (hx : x < u) (hy : u ≤ y)
    (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x)
    (h : Connected (n+(u-c)) (Price.copy M c u cap) p x y) :
    heads C T c u p x = heads C T c u p y := by
  have a := s.at_input pos ready tx.bounds.1 hx tx
  have hp := Nat.lt_of_le_of_lt tx.bounds.1 hx
  rw [heads_input tx.bounds.1 hx]
  by_cases l : p < c
  · have e := s.project h
    rw [origin_input hp,read_input hx,read_old (.inl l)] at e
    rw [heads_old (.inl l) hy, origin_input hp, ← pos.constant a e,
      Price.old_of_lt (s.frozen_low pos l hx hy h a)]
  · rw [heads_new (by omega : c ≤ p) hp hy]
    exact pos.constant a (s.mixed_new (by omega) hx hy h).2.1

theorem constant (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x)
    (h : Connected (n+(u-c)) (Price.copy M c u cap) p x y) :
    heads C T c u p x = heads C T c u p y := by
  have a := s.ticket pos.registry ready tx
  have same := pos.constant a (s.project h)
  by_cases hx : x < u
  · by_cases hy : y < u
    · simp only [heads,if_pos (Or.inl hx : x < u ∨ c ≤ p ∧ p < u),
        if_pos (Or.inl hy : y < u ∨ c ≤ p ∧ p < u),same]
    · exact s.mixed_constant pos ready hx (by omega) tx h
  by_cases hy : y < u
  · exact (s.mixed_constant pos ready hy (by omega) (tx.move h) h.symm).symm
  simp only [heads,hx,hy,false_or,same]

theorem new_bound (hp : c ≤ p) (hp' : p < u)
    (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x) :
    heads C T c u p x < C u := by
  obtain ⟨a,ha,xa⟩ := s.new_member hp hp' tx
  rw [s.constant pos ready tx xa,heads_input xa.bounds.2.2.1 ha]
  exact Nat.lt_of_le_of_lt
    (pos.upper (s.at_input pos ready xa.bounds.2.2.1 ha (tx.move xa))) (pos.increasing ha s.un)

theorem view (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x) :
    View C c u p (heads C T c u p x) (T (origin c u p) (read c u p x)) := by
  have a := s.ticket pos.registry ready tx
  have inc := pos.increasing s.cu s.un
  by_cases hx : x < u
  · have hp := Nat.lt_of_le_of_lt tx.bounds.1 hx
    rw [heads_input tx.bounds.1 hx,origin_input hp,read_input hx]
    rw [origin_input hp,read_input hx] at a
    exact view_input p hp (Nat.lt_of_le_of_lt (pos.upper a) (pos.increasing hx s.un))
      (fun h => Nat.le_trans (mono_C pos.increasing h (Nat.lt_trans hp s.un)) (pos.lower a))
  by_cases hn : c ≤ p ∧ p < u
  · have hb := s.new_bound pos ready hn.1 hn.2 tx
    rw [heads_new hn.1 hn.2 (by omega)] at hb ⊢
    rw [origin_input hn.2,read_new hn.1 hn.2 (by omega : u ≤ x)] at a ⊢
    exact view_input p hn.2 hb (fun h =>
      Nat.le_trans (mono_C pos.increasing h (Nat.lt_trans hn.2 s.un)) (pos.lower a))
  have hpo : p < c ∨ u ≤ p := by omega
  rw [heads_old hpo (by omega : u ≤ x),read_old hpo]
  rw [read_old hpo] at a
  have hb := tx.bounds
  exact view_old inc hpo (fun h => Nat.le_trans
    (mono_C pos.increasing (origin_le h s.cu) (origin_bound s.un (Nat.lt_of_le_of_lt hb.1 hb.2)))
    (pos.lower a))

theorem lower (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x) :
    roles C c u p ≤ heads C T c u p x := by
  have a := s.ticket pos.registry ready tx
  have lo := pos.lower a
  by_cases hx : x < u
  · have hp := Nat.lt_of_le_of_lt tx.bounds.1 hx
    rw [roles_input hp,heads_input tx.bounds.1 hx]
    rw [origin_input hp,read_input hx] at lo
    exact lo
  by_cases hn : c ≤ p ∧ p < u
  · rw [roles_input hn.2,heads_new hn.1 hn.2 (by omega)]
    rw [origin_input hn.2,read_new hn.1 hn.2 (by omega : u ≤ x)] at lo
    exact lo
  have hpo : p < c ∨ u ≤ p := by omega
  rw [heads_old hpo (by omega : u ≤ x)]
  rw [read_old hpo] at lo
  rcases hpo with low|high
  · have hp := Nat.lt_trans low s.cu
    rw [roles_input hp]
    rw [origin_input hp] at lo ⊢
    exact Nat.le_trans lo (old_up _ _ _)
  · rw [roles_suffix high]
    exact mono_old lo

theorem upper (tx : Ticket (n+(u-c)) (Price.copy M c u cap) p x) :
    heads C T c u p x ≤ roles C c u x := by
  have a := s.ticket pos.registry ready tx
  by_cases hx : x < u
  · rw [heads_input tx.bounds.1 hx,roles_input hx]
    exact pos.upper (s.at_input pos ready tx.bounds.1 hx tx)
  by_cases hn : c ≤ p ∧ p < u
  · exact Nat.le_trans (Nat.le_of_lt (s.new_bound pos ready hn.1 hn.2 tx))
      (role_ge s.cu s.un pos.increasing (by omega) tx.bounds.2)
  have hpo : p < c ∨ u ≤ p := by omega
  rw [heads_old hpo (by omega : u ≤ x),roles_suffix (by omega : u ≤ x)]
  rw [read_old hpo] at a
  exact mono_old (pos.upper a)

theorem ordered_input (hx : x < u)
    (tp : Ticket (n+(u-c)) (Price.copy M c u cap) p x)
    (tq : Ticket (n+(u-c)) (Price.copy M c u cap) q x) (hpq : p < q) :
    heads C T c u p x < heads C T c u q x := by
  rw [heads_input tp.bounds.1 hx,heads_input tq.bounds.1 hx]
  exact pos.ordered (s.at_input pos ready tp.bounds.1 hx tp)
    (s.at_input pos ready tq.bounds.1 hx tq) hpq

theorem ordered (tp : Ticket (n+(u-c)) (Price.copy M c u cap) p x)
    (tq : Ticket (n+(u-c)) (Price.copy M c u cap) q x) (hpq : p < q) :
    heads C T c u p x < heads C T c u q x := by
  by_cases hx : x < u
  · exact s.ordered_input pos ready hx tp tq hpq
  by_cases hq : c ≤ q ∧ q < u
  · obtain ⟨a,ha,xa⟩ := s.new_member hq.1 hq.2 tq
    have xa' := xa.weaken (Nat.le_of_lt hpq)
    rw [s.constant pos ready tp xa',s.constant pos ready tq xa]
    exact s.ordered_input pos ready ha (tp.move xa') (tq.move xa) hpq
  by_cases hp : c ≤ p ∧ p < u
  · exact Nat.lt_of_lt_of_le (s.new_bound pos ready hp.1 hp.2 tp)
      ((s.view pos ready tq).large (by omega))
  have op : p < c ∨ u ≤ p := by omega
  have oq : q < c ∨ u ≤ q := by omega
  have hcu := s.cu
  have lt : origin c u p < origin c u q := by
    unfold origin
    split <;> split <;> omega
  have ap := s.ticket pos.registry ready tp
  have aq := s.ticket pos.registry ready tq
  rw [read_old op] at ap
  rw [read_old oq] at aq
  rw [heads_old op (by omega : u ≤ x),heads_old oq (by omega : u ≤ x)]
  exact Price.old_strict (pos.ordered ap aq lt)

theorem placement :
    Placement (n+(u-c)) (Price.copy M c u cap)
      (Ticket (n+(u-c)) (Price.copy M c u cap)) (roles C c u) (heads C T c u) := by
  refine ⟨ticket_registry, fun l h => roles_inc s.cu s.un pos.increasing l h,
    fun t h => s.constant pos ready t h, fun t => s.lower pos ready t,
    fun t => s.upper pos ready t, ?_, ?_, fun a b l => s.ordered pos ready a b l⟩
  · intro p x y tx hy eq
    have vp := s.view pos ready tx
    have vy := view_roles s.cu s.un pos.increasing hy
    rw [← eq] at vy
    have a := s.ticket pos.registry ready tx
    have pxy := pos.semantic a (origin_bound s.un hy) (vp.origin_eq.symm.trans vy.origin_eq)
    have e := vp.equal vy s.cu (fun _ => pxy.1)
    subst y
    exact ⟨rfl,s.semantic_map tx pxy.2⟩
  · intro p q x y tx ty eq
    have vp := s.view pos ready tx
    have vq := s.view pos ready ty
    rw [← eq] at vq
    exact vp.equal vq s.cu (pos.unique
      (s.ticket pos.registry ready tx) (s.ticket pos.registry ready ty))

end Step

end Migration
end OneY.PairPTO
