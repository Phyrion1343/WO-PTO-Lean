import OneYTruth.Gap.HistorySlice

/-!
# Absoluteness in transitive search domains

A level used as the search domain need not be a model of the thin
theory. It suffices here that it is transitive, contains the internal
omega and contains the head's syntax. In the upward direction the
smaller model's valuation domain only supplies append closure. In the
downward direction its internally available functions are all already
covered by the larger model's statement.
-/
namespace OmegaY.PTO.Gap.Thin
open Reduct Levels Truth
variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}

namespace Parse
structure Window (V : ℕ → U → U → Prop) (T : ℕ → W → W → Prop) extends Passage V T where
  read : ∀ {f n}, Well T f n → ∃ x y, e x = f ∧ e y = n ∧ Well V x y
  nums : ∀ {n}, FiniteOrd T n → ∃ x, e x = n

namespace Window
variable (G : HeadData T) (B : Window V T)

theorem functionTo (a f : U) :
    Val.FunctionTo V a f ↔ Val.FunctionTo T (B.e a) (B.e f) := by
  constructor
  · rintro ⟨n,h,p,q⟩
    refine ⟨_,(B.finite _).mp h,(B.onDomain _ _).mp p,?_⟩
    intro i y e
    obtain ⟨⟨i,rfl⟩,⟨y,rfl⟩⟩ := B.entry_coords e
    exact (B.mem _ _).mp (q _ _ ((B.entry _ _ _).mpr e))
  rintro ⟨n,h,p,q⟩
  obtain ⟨n,rfl⟩ := B.nums h
  exact ⟨_,(B.finite _).mpr h,(B.onDomain _ _).mpr p,
    fun _ _ e => (B.mem _ _).mpr (q _ _ ((B.entry _ _ _).mp e))⟩

theorem admissible (d f v n : U) :
    Admissible V d f v n ↔ Admissible T (B.e d) (B.e f) (B.e v) (B.e n) := by
  refine and_congr (B.mem _ _) (and_congr (B.onDomain _ _) ⟨B.well_up,fun h => ?_⟩)
  obtain ⟨x,y,p,q,t⟩ := B.read h
  obtain rfl := B.e.injective p
  obtain rfl := B.e.injective q
  exact t

theorem admissible_preimage {d : U} {f v n : W} (h : Admissible T (B.e d) f v n) :
    ∃ x y z, B.e x = f ∧ B.e y = v ∧ B.e z = n ∧ Admissible V d x y z := by
  obtain ⟨y,rfl⟩ := B.down _ _ h.1
  obtain ⟨x,z,rfl,rfl,_⟩ := B.read h.2.2
  exact ⟨x,y,z,rfl,rfl,rfl,(B.admissible _ _ _ _).mpr h⟩

theorem legal_absolute (b d f p : U) :
    Legal V (tests V) b d f p ↔ Legal T (tests T) (B.e b) (B.e d) (B.e f) (B.e p) := by
  apply and_congr (B.mem _ _)
  constructor
  · rintro ⟨n,m,u,s,t⟩
    exact ⟨_,_,(B.onDomain _ _).mp u,(B.succ _ _).mp s,B.well_up t⟩
  rintro ⟨n,m,u,s,t⟩
  obtain ⟨x,m,h,rfl,p⟩ := B.read t
  obtain rfl := B.e.injective h
  obtain ⟨n,rfl⟩ := B.down _ _ ((s _).mpr (.inr rfl))
  exact ⟨n,m,(B.onDomain _ _).mpr u,(B.succ _ _).mpr s,p⟩

theorem legal_preimage {b d : U} {f p : W} (h : Legal T (tests T) (B.e b) (B.e d) f p) :
    ∃ x y, B.e x = f ∧ B.e y = p ∧ Legal V (tests V) b d x y := by
  obtain ⟨y,rfl⟩ := B.down _ _ h.1
  have a := h.2
  obtain ⟨_,_,_,_,q⟩ := a
  obtain ⟨x,_,rfl,_,_⟩ := B.read q
  exact ⟨x,y,rfl,rfl,(B.legal_absolute _ _ _ _).mpr h⟩


include G

theorem domain (a d : U) :
    Val.Domain V a d ↔ Val.Domain T (B.e a) (B.e d) := by
  have empty := B.exists_mem (P := Val.Empty V) (Q := Val.Empty T) d B.vacant
  have add := B.forall_mem (P := fun f => ∀ x, Mem V x a →
      ∃ w, Mem V w d ∧ Val.Append V f x w)
    (Q := fun f => ∀ x, Mem T x (B.e a) → ∃ w, Mem T w (B.e d) ∧ Val.Append T f x w) d
    (fun f => B.forall_mem _ (fun x => B.exists_mem _ (fun w => B.append G w f x)))
  constructor
  · rintro ⟨c,e,r⟩
    apply (Val.domain_iff_local G).mpr
    refine ⟨?_,empty.mp e,add.mp r⟩
    intro f l
    obtain ⟨f,rfl⟩ := B.down _ _ l
    exact (B.functionTo _ _).mp ((c _).mp ((B.mem _ _).mpr l))
  rintro ⟨c,e,r⟩
  exact ⟨fun f => (B.mem _ _).trans ((c _).trans (B.functionTo a f).symm),
    empty.mpr e,add.mpr r⟩

theorem row_absolute (a d t : U) :
    RowTest V a d t ↔ RowTest T (B.e a) (B.e d) (B.e t) := by
  have adm := B.admissible
  have pre := @admissible_preimage U W V T B
  have dom := B.domain G a d
  constructor
  · rintro ⟨l,c,r⟩
    refine ⟨dom.mp l,?_,?_⟩
    · intro z m
      obtain ⟨z,rfl⟩ := B.down _ _ m
      obtain ⟨f,v,n,p,b⟩ := c _ ((B.mem _ _).mpr m)
      exact ⟨_,_,_,(B.pair _ _ _).mp p,(adm _ _ _ _).mp b⟩
    intro f v n h
    obtain ⟨f,v,n,rfl,rfl,rfl,b⟩ := pre h
    exact (B.entry _ _ _).symm.trans ((r _ _ _ b).trans (B.toPassage.eval G _ _ _ _ _ _))
  · rintro ⟨l,c,r⟩
    refine ⟨dom.mpr l,?_,?_⟩
    · intro z m
      obtain ⟨f,v,n,p,b⟩ := c _ ((B.mem _ _).mp m)
      obtain ⟨f,v,n,rfl,rfl,rfl,h⟩ := pre b
      exact ⟨_,_,_,(B.pair _ _ _).mpr p,h⟩
    intro f v n h
    exact (B.entry _ _ _).trans ((r _ _ _ ((adm _ _ _ _).mp h)).trans
      (B.toPassage.eval G _ _ _ _ _ _).symm)

theorem def_absolute (a b d t : U) :
    Def V (tests V) a b d t ↔ Def T (tests T) (B.e a) (B.e b) (B.e d) (B.e t) := by
  have legal := B.legal_absolute b d
  have decode := @legal_preimage U W V T B b d
  have defines := B.toPassage.defines G b d t
  constructor
  · rintro ⟨u,z⟩
    constructor
    · intro x m
      obtain ⟨x,rfl⟩ := B.down _ _ m
      obtain ⟨f,p,l,q⟩ := u _ ((B.mem _ _).mpr m)
      exact ⟨_,_,(legal _ _).mp l,(defines _ _ _).mp q⟩
    intro f p l
    obtain ⟨f,p,rfl,rfl,h⟩ := decode l
    obtain ⟨x,r,q⟩ := z f p h
    exact ⟨_,(B.mem _ _).mp r,(defines _ _ _).mp q⟩
  · rintro ⟨u,z⟩
    constructor
    · intro x m
      obtain ⟨f,p,l,q⟩ := u _ ((B.mem _ _).mp m)
      obtain ⟨f,p,rfl,rfl,h⟩ := decode l
      exact ⟨_,_,h,(defines _ _ _).mpr q⟩
    intro f p l
    obtain ⟨x,r,q⟩ := z _ _ ((legal _ _).mp l)
    obtain ⟨x,rfl⟩ := B.down _ _ r
    exact ⟨_,(B.mem _ _).mpr r,(defines _ _ _).mpr q⟩

theorem successor_absolute (g i a : U) :
    Successor V (tests V) g i a ↔ Successor T (tests T) (B.e g) (B.e i) (B.e a) := by
  have r (j : U) := B.forall_row (P := Def V (tests V) a)
    (Q := Def T (tests T) (B.e a)) g j (def_absolute G B a)
  constructor
  · intro s j l
    obtain ⟨j,rfl⟩ := B.down _ _ l.1
    exact (r j).mp (s _ ((B.before _ _).mpr l))
  intro s j l
  exact (r j).mpr (s _ ((B.before _ _).mp l))

theorem check_absolute (η g i a v t : U) :
    CheckRow V (tests V) η g i a v t ↔ CheckRow T (tests T) (B.e η) (B.e g) (B.e i) (B.e a) (B.e v) (B.e t) := by
  exact and_congr (B.through _ _) (and_congr (B.single _ _ _ _ _)
    (and_congr (row_absolute G B _ _ _)
      (and_congr (imp_congr (B.vacant _) (B.vacant _))
        (and_congr (B.limit _ _ _) (successor_absolute G B _ _ _)))))

theorem rows_absolute (η g : U) :
    Levels.Rows V (tests V) η g ↔ Levels.Rows T (tests T) (B.e η) (B.e g) := by
  have test := check_absolute G B η g
  constructor
  · intro s i a v t h
    obtain ⟨⟨i,rfl⟩,⟨a,rfl⟩,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage h
    exact (test _ _ _ _).mp (s _ _ _ _ ((B.record _ _ _ _ _).mpr h))
  intro s i a v t h
  exact (test _ _ _ _).mpr (s _ _ _ _ ((B.record _ _ _ _ _).mp h))

theorem history_absolute (η g a : U) :
    Levels.History V (tests V) η g a ↔ Levels.History T (tests T) (B.e η) (B.e g) (B.e a) := by
  refine and_congr (B.ordinal _) (and_congr (B.clean _ _) (and_congr (B.total _ _)
    (and_congr (rows_absolute G B _ _) ?_)))
  constructor
  · rintro ⟨v,t,m⟩
    exact ⟨_,_,(B.record _ _ _ _ _).mp m⟩
  rintro ⟨v,t,m⟩
  obtain ⟨_,_,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage m
  exact ⟨v,t,(B.record _ _ _ _ _).mpr m⟩


#print axioms history_absolute
end Window

/-- The level need only contain the elements of its members, the
set of numbers, and enough syntax certificates. -/
abbrev Inside (V : ℕ → U → U → Prop) (a : U) := {x : U // Mem V x a}
def inner (V : ℕ → U → U → Prop) (a : U) (i : ℕ) (x y : Inside V a) :=
  V i x.val y.val

namespace Inside
variable {a : U} (H : HeadData V) (tr : Head.Trans V a) (w : Mem V H.omega a)

include tr in
theorem inductive_iff (b : Inside V a) :
    Head.Inductive (inner V a) b ↔ Head.Inductive V b.val := by
  constructor
  · rintro ⟨⟨x,m,e⟩,s⟩
    refine ⟨⟨x.val,m,fun y l => e ⟨y,tr _ x.property _ l⟩ l⟩,?_⟩
    intro x l
    let u : Inside V a := ⟨x,tr _ b.property _ l⟩
    obtain ⟨y,h,p⟩ := s u l
    refine ⟨y.val,h,fun z => ⟨?_,?_⟩⟩
    · intro k
      exact ((p ⟨z,tr _ y.property _ k⟩).mp k).imp id (congrArg Subtype.val)
    rintro (k|rfl)
    · exact (p ⟨_,tr _ u.property _ k⟩).mpr (.inl k)
    exact (p u).mpr (.inr rfl)
  rintro ⟨⟨x,m,e⟩,s⟩
  refine ⟨⟨⟨x,tr _ b.property _ m⟩,m,fun y => e y.val⟩,?_⟩
  intro x l
  obtain ⟨y,h,p⟩ := s x.val l
  exact ⟨⟨y,tr _ b.property _ h⟩,h,fun z =>
    (p z.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩

include tr w in
theorem finite_iff (n : Inside V a) :
    FiniteOrd (inner V a) n ↔ FiniteOrd V n.val := by
  constructor
  · intro l b h
    exact H.least.2 b h _ (l ⟨_,w⟩ ((inductive_iff tr _).mpr H.least.1))
  exact fun l b h => l b.val ((inductive_iff tr _).mp h)

def passage (H : HeadData V) (tr : Head.Trans V a) (w : Mem V H.omega a) :
    Passage (inner V a) V where
  e := ⟨Subtype.val,Subtype.val_injective⟩
  mem _ _ := Iff.rfl
  down x y m := ⟨⟨y,tr _ x.property _ m⟩,rfl⟩
  finite := finite_iff H tr w

def Syntax (V : ℕ → U → U → Prop) (a : U) :=
  ∀ {f n}, Well V f n → ∃ x y : Inside V a, x.val = f ∧ y.val = n ∧ Well (inner V a) x y

def asWindow (H : HeadData V) (tr : Head.Trans V a) (w : Mem V H.omega a)
    (s : Syntax V a) : Window (inner V a) V where
  toPassage := passage H tr w
  read := s
  nums := fun n => ⟨⟨_,tr _ w _ (n _ H.least.1)⟩,rfl⟩

include tr w in
theorem contains_head (old : ∀ b : Old V, Mem V b.val a) : Syntax V a := by
  let B : Passage (part V) (inner V a) := {
    e := ⟨fun x => ⟨x.val,old x⟩,fun _ _ q => Subtype.ext (congrArg (fun z : Inside V a => z.val) q)⟩
    mem := fun _ _ => Iff.rfl
    down := fun x y m => ⟨⟨y.val,H.closed x.property m⟩,Subtype.ext rfl⟩
    finite := fun x => ((Bound.includeHead H).finite x).trans
      (finite_iff H tr w ⟨x.val,old x⟩).symm
  }
  intro f n p
  obtain ⟨x,y,l,r,q⟩ := well_old H p
  exact ⟨_,_,l,r,B.well_up q⟩

include tr w in
theorem history (s : Syntax V a) (i g x : Inside V a) :
    Levels.History.Runs (inner V a) i g x ↔ Levels.History.Runs V i.val g.val x.val :=
  (asWindow H tr w s).history_absolute H _ _ _

#print axioms contains_head
#print axioms history
end Inside
end Parse
end OmegaY.PTO.Gap.Thin
