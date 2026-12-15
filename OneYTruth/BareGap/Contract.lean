import OneYTruth.BareGap.Refill

/-! A signed computation at a static location is checked in all its future
prefixes. A call uses only lower static grades. There is no moving key. -/
namespace OmegaY.PTO.Gap.Comp.Static
open Aux Function OmegaY.Keys
variable {D n i j k : ℕ} {X : Type} [LinearOrder X]
namespace Stage
variable {T : Stage D X} {w u z : T.State} {c x y : X} {f g : X → X}
variable {p q : F 0 0 0} {v v' : Store 0 0 0 X} {d : Bool} {t t' : Tag 0 0 0 X}

def level : Tag 0 0 0 X → ℕ
  | .imp _ _ p q => max p.shape.depth q.shape.depth + 1
  | .all _ _ _ _ p => p.shape.depth + 1
  | _ => 0

def tick (d : Bool) := if d then 0 else 1
def fee (d : Bool) (t : Tag 0 0 0 X) := 4 * level t + tick d
def guard (p : F 0 0 0) := 4 * p.shape.depth + 2

omit [LinearOrder X] in
theorem level_map : level (t.map f) = level t := by cases t <;> rfl
omit [LinearOrder X] in
theorem level_eq (h : Same t t') : level t = level t' := by cases h <;> rfl

theorem label_level (v : Store 0 0 0 X) (p : F 0 0 0) :
    level (label .outer v p) = p.shape.depth := by
  cases p with
  | all | imp => rfl
  | atom a =>
    cases a with
    | call j => exact Fin.elim0 j
    | bot | mem => rfl
    | _ => simp only [label,evalAtom,Tag.bit]; split <;> rfl

theorem public_lt (d : Bool) (v : Store 0 0 0 X) (p : F 0 0 0) :
    fee d (label .outer v p) < guard p := by
  rw [fee,label_level,guard]
  cases d <;> simp [tick]

variable (T)
def Win (w : T.State) := Answer T.P w.b w.tickets

/-- Actual answer to a single call. The 'member' case is separate
because the payload is a positive witness at the new endpoint. -/
def Consume (w : T.State) (H : Bool → Tag 0 0 0 X → Prop) :
    Bool → Tag 0 0 0 X → Prop
  | false,t => H true t → T.Win w
  | true,.unit => True
  | true,.empty => T.Win w
  | true,.member n .outside => n ∈ w.tickets
  | true,.member n (.registered c p x num real ord) =>
    T.Edge (guard p) c w.b ∧ H true (label .outer ⟨update num x n,real,ord⟩ p)
  | true,.query j _ _ => Fin.elim0 j
  | true,.imp M v p q => H true (label M v p) → H false (label M v q) → T.Win w
  | true,.all M v s i p => ∀ z, Live w w.b s z →
      H false (label M (put v s i z) p) → T.Win w

def Physical (w : T.State) (x : X) : Tag 0 0 0 X → Prop
  | .unit | .empty => True
  | .member _ y => y.live w x
  | .query j _ _ => Fin.elim0 j
  | .imp M v p q => Mode.present w x M ∧ Prior w x v (.imp p q)
  | .all M v s i p => Mode.present w x M ∧ Prior w x v (.all s i p)

/-- Existentially forget the choice of unused slots. The tag against
which the contract is checked need only agree on free names. -/
def ClaimAt (w : T.State) (H : X → Bool → Tag 0 0 0 X → Prop)
    (d : Bool) (t : Tag 0 0 0 X) :=
  ∃ x, w.Site x ∧ T.Physical w x t ∧ level t ≤ D ∧
    T.Edge (fee d t) x w.b ∧ ∃ a, Same a t ∧ H x d a

variable [WellFoundedLT X]

def main (x : X)
    (ih : ∀ z, z < x → T.State → Bool → Tag 0 0 0 X → Prop)
    (w : T.State) (d : Bool) (t : Tag 0 0 0 X) : Prop :=
  ∀ u f, World.Future T.W w x u f →
    T.Consume u (T.ClaimAt u (fun z d a => if h : z < x then ih z h u d a else False))
      d (t.map f)

noncomputable def Good (x : X) : T.State → Bool → Tag 0 0 0 X → Prop :=
  wellFounded_lt.fix (C := fun _ => T.State → Bool → Tag 0 0 0 X → Prop) T.main x

def Holds (w : T.State) (d : Bool) (t : Tag 0 0 0 X) :=
  T.ClaimAt w (fun x => T.Good x w) d t

def data : Data 0 0 0 (Real 0 0 0 X) X T.State where
  win := T.Win
  pay n w := T.Pay w (top D + 1) n
  ok w v := Ready w w.b v
  name w s a := Live w w.b s a
  has w d v p := T.Holds w d (label .outer v p)

variable {T}
theorem good_iff :
    T.Good x w d t ↔ ∀ u f, World.Future T.W w x u f →
      T.Consume u (T.Holds u) d (t.map f) := by
  unfold Good
  rw [WellFounded.fix_eq]
  unfold main
  apply forall_congr'
  intro u
  apply forall_congr'
  intro f
  apply forall_congr'
  intro e
  have h : T.ClaimAt u (fun z d a => if h : z < x then (fun _ : z < x => T.Good z u d a) h else False) =
      T.Holds u := by
    funext d a
    apply propext
    constructor
    · rintro ⟨z,site,h,l,r,b,k,t'⟩
      exact ⟨z,site,h,l,r,b,k,by simpa only [dif_pos (r.lt.trans_le e.bound)] using t'⟩
    · rintro ⟨z,site,h,l,r,b,k,t'⟩
      exact ⟨z,site,h,l,r,b,k,by simpa only [dif_pos (r.lt.trans_le e.bound)] using t'⟩
  exact iff_of_eq (congrArg (fun H => T.Consume u H d (t.map f)) h)

theorem Good.move {z} (h : T.Good x w d t) (s : w.Site x) (l : x < c)
    (e : World.Embed T.W w c u f) (a : World.Future T.W u (f x) z g) :
    T.Consume z (T.Holds z) d ((t.map f).map g) := by
  rw [Tag.compose]
  exact good_iff.mp h _ _ (e.later s l a)

theorem Good.transport (h : T.Good x w d t) (s : w.Site x) (l : x < c)
    (e : World.Embed T.W w c u f) : T.Good (f x) u d (t.map f) :=
  good_iff.mpr fun _ _ a => h.move s l e a



omit [WellFoundedLT X] in
theorem supports (h : T.Physical w x t) (s : Same t t') : T.Physical w x t' := by
  cases s with
  | atom => exact h
  | imp a | all a =>
    refine ⟨h.1,?_⟩
    intro b k l
    rw [← a b k l]
    exact h.2 _ _ l

omit [WellFoundedLT X] in
theorem physical_map (h : T.Physical w x t) (e : World.Embed T.W w c u f)
    (s : w.Site x) (l : x < c) : T.Physical u (f x) (t.map f) := by
  cases t with
  | imp M | all M =>
    cases M with
    | outer => exact ⟨trivial,e.prior s l h.2⟩
    | localAt i => exact Fin.elim0 i
  | unit | empty => trivial
  | member => exact Real.live_map e h l.le (fun y a => e.less a.mem s.mem l)
  | query i => exact Fin.elim0 i

theorem Holds.cast (h : T.Holds w d t) (s : Same t t') : T.Holds w d t' := by
  obtain ⟨x,a,b,c,e,z,m,g⟩ := h
  unfold fee at e
  rw [level_eq s] at c e
  exact ⟨x,a,supports b s,c,e,z,m.trans s,g⟩

theorem Holds.map (h : T.Holds w d t) (e : World.Embed T.W w w.b u f)
    (z : ∀ x, w.Site x → T.Edge (fee d t) x w.b → T.Edge (fee d t) (f x) u.b) :
    T.Holds u d (t.map f) := by
  obtain ⟨x,a,b,c,h,l,m,g⟩ := h
  have lt := h.lt
  refine ⟨f x,e.sites _ a lt,physical_map b e a lt,?_,?_,l.map f,m.map f,g.transport a lt e⟩
  · rwa [level_map]
  · rw [fee,level_map]
    exact z _ a h

theorem Flow.transport (e : T.Flow w u f i) (h : T.Holds w d t)
    (l : fee d t < i) : T.Holds u d (t.map f) := h.map e.toEmbed (e.ends _ l)

theorem Flow.all (e : T.Flow w u f i) (h : T.Holds w d t) (l : top D ≤ i) :
    T.Holds u d (t.map f) := by
  apply e.transport h
  obtain ⟨_,_,_,le,_⟩ := h
  unfold top at l
  cases d <;> simp [fee,tick] <;> omega

theorem Flow.push (e : T.Flow w u f i) (l : top D ≤ i) :
    T.data.Push w u (ren 0 0 0 f) := by
  refine ⟨fun h => e.ready h,?_⟩
  intro v d p a h
  change T.Holds u d (label (Mode.map f .outer) (Store.map f v) p)
  rw [e.toEmbed.label (M := .outer) trivial a p]
  exact e.all h l

theorem height (h : T.data.has w d v p) : p.shape.depth ≤ D := by
  obtain ⟨_,_,_,le,_⟩ := h
  rwa [label_level] at le

#print axioms Flow.push
end Stage
end OmegaY.PTO.Gap.Comp.Static
