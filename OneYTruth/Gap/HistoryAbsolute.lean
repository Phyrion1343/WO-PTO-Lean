import OneYTruth.Gap.TruthAbsolute

/-!
# Absoluteness of an entire given constructible history

All records, values and level members of an old history have preimages.
For Def, all syntactically legal formulas have preimages as well, so
both directions of the successor clause are preserved. This establishes
the transfer of a certificate. Existence and placement of a certificate
are separate construction problems.
-/
namespace OmegaY.PTO.Gap.Thin
open Reduct Levels
variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}

namespace Parse.Passage
variable (B : Passage V T)

theorem forall_mem {P : U → Prop} {Q : W → Prop} (x : U)
    (h : ∀ i, P i ↔ Q (B.e i)) :
    (∀ i, Mem V i x → P i) ↔ (∀ i, Mem T i (B.e x) → Q i) := by
  constructor
  · intro s i m
    obtain ⟨i,rfl⟩ := B.down _ _ m
    exact (h _).mp (s i ((B.mem _ _).mpr m))
  exact fun s i m => (h _).mpr (s _ ((B.mem _ _).mp m))

theorem exists_mem {P : U → Prop} {Q : W → Prop} (x : U)
    (h : ∀ i, P i ↔ Q (B.e i)) :
    (∃ i, Mem V i x ∧ P i) ↔ (∃ i, Mem T i (B.e x) ∧ Q i) := by
  constructor
  · rintro ⟨i,m,p⟩
    exact ⟨_,(B.mem _ _).mp m,(h _).mp p⟩
  · rintro ⟨i,m,p⟩
    obtain ⟨i,rfl⟩ := B.down _ _ m
    exact ⟨i,(B.mem _ _).mpr m,(h _).mpr p⟩

theorem members_iff {P : U → Prop} {Q : W → Prop} (x : U)
    (h : ∀ i, P i ↔ Q (B.e i)) (pre : ∀ y, Q y → ∃ i, B.e i = y) :
    (∀ i, Mem V i x ↔ P i) ↔ (∀ i, Mem T i (B.e x) ↔ Q i) := by
  constructor
  · intro s i
    constructor
    · intro m
      obtain ⟨i,rfl⟩ := B.down _ _ m
      exact (h i).mp ((s i).mp ((B.mem _ _).mpr m))
    · intro q
      obtain ⟨i,rfl⟩ := pre i q
      exact (B.mem _ _).mp ((s i).mpr ((h i).mpr q))
  exact fun s i => (B.mem _ _).trans ((s _).trans (h _).symm)

theorem transitive (x : U) : Head.Trans V x ↔ Head.Trans T (B.e x) := by
  unfold Head.Trans
  apply B.forall_mem
  intro i
  exact B.forall_mem i fun j => B.mem _ _

theorem ordinal (x : U) : Head.Ord V x ↔ Head.Ord T (B.e x) :=
  and_congr (B.transitive x) (B.forall_mem x B.transitive)

theorem through (η i : U) : Through V η i ↔ Through T (B.e η) (B.e i) :=
  or_congr (B.mem _ _) B.e.injective.eq_iff.symm

theorem through_preimage {η : U} {i : W} (p : Through T (B.e η) i) : ∃ x, B.e x = i :=
  p.elim (B.down _ _) (fun e => ⟨_,e.symm⟩)

theorem vacant (i : U) : Vacant V i ↔ Vacant T (B.e i) := by
  constructor
  · intro h j m
    obtain ⟨x,rfl⟩ := B.down _ _ m
    exact h _ ((B.mem _ _).mpr m)
  exact fun h j m => h _ ((B.mem _ _).mp m)

theorem before (j i : U) : Levels.Before V j i ↔ Levels.Before T (B.e j) (B.e i) :=
  and_congr (B.mem _ _) (B.forall_mem i (fun _ => B.through j _))

theorem has_before (i : U) : (∃ j, Levels.Before V j i) ↔ (∃ j, Levels.Before T j (B.e i)) := by
  constructor
  · rintro ⟨j,p⟩
    exact ⟨_,(B.before j i).mp p⟩
  rintro ⟨j,p⟩
  obtain ⟨j,rfl⟩ := B.down _ _ p.1
  exact ⟨j,(B.before j i).mpr p⟩

theorem triple (z i a v t : U) :
    Triple V z i a v t ↔ Triple T (B.e z) (B.e i) (B.e a) (B.e v) (B.e t) := by
  constructor
  · rintro ⟨m,n,l,k,p⟩
    exact ⟨_,_,(B.pair _ _ _).mp l,(B.pair _ _ _).mp k,(B.pair _ _ _).mp p⟩
  · rintro ⟨m,n,l,k,p⟩
    obtain ⟨m,rfl⟩ := (B.coords l).2
    obtain ⟨n,rfl⟩ := (B.coords k).2
    exact ⟨_,_,(B.pair _ _ _).mpr l,(B.pair _ _ _).mpr k,(B.pair _ _ _).mpr p⟩

theorem triple_preimage {z : U} {i a v t : W} (h : Triple T (B.e z) i a v t) :
    (∃ x, B.e x = i) ∧ (∃ x, B.e x = a) ∧ (∃ x, B.e x = v) ∧ (∃ x, B.e x = t) := by
  obtain ⟨m,n,l,k,p⟩ := h
  obtain ⟨x,⟨m,rfl⟩⟩ := B.coords l
  obtain ⟨y,⟨n,rfl⟩⟩ := B.coords k
  exact ⟨x,y,B.coords p⟩

theorem record (g i a v t : U) :
    Levels.Row V g i a v t ↔ Levels.Row T (B.e g) (B.e i) (B.e a) (B.e v) (B.e t) := by
  unfold Levels.Row
  exact B.exists_mem g fun _ => B.triple _ _ _ _ _

theorem record_preimage {g : U} {i a v t : W} (h : Levels.Row T (B.e g) i a v t) :
    (∃ x, B.e x = i) ∧ (∃ x, B.e x = a) ∧ (∃ x, B.e x = v) ∧ (∃ x, B.e x = t) := by
  obtain ⟨z,m,p⟩ := h
  obtain ⟨z,rfl⟩ := B.down _ _ m
  exact B.triple_preimage p

theorem exists_row {P : U → U → U → Prop} {Q : W → W → W → Prop} (g i : U)
    (h : ∀ a v t, P a v t ↔ Q (B.e a) (B.e v) (B.e t)) :
    (∃ a v t, Levels.Row V g i a v t ∧ P a v t) ↔
      (∃ a v t, Levels.Row T (B.e g) (B.e i) a v t ∧ Q a v t) := by
  constructor
  · rintro ⟨a,v,t,m,k⟩
    exact ⟨_,_,_,(B.record _ _ _ _ _).mp m,(h _ _ _).mp k⟩
  rintro ⟨a,v,t,m,k⟩
  obtain ⟨_,⟨a,rfl⟩,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage m
  exact ⟨a,v,t,(B.record _ _ _ _ _).mpr m,(h _ _ _).mpr k⟩

theorem forall_row {P : U → U → U → Prop} {Q : W → W → W → Prop} (g i : U)
    (h : ∀ a v t, P a v t ↔ Q (B.e a) (B.e v) (B.e t)) :
    (∀ a v t, Levels.Row V g i a v t → P a v t) ↔
      (∀ a v t, Levels.Row T (B.e g) (B.e i) a v t → Q a v t) := by
  constructor
  · intro s a v t m
    obtain ⟨_,⟨a,rfl⟩,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage m
    exact (h _ _ _).mp (s _ _ _ ((B.record _ _ _ _ _).mpr m))
  exact fun s a v t m => (h _ _ _).mpr (s _ _ _ ((B.record _ _ _ _ _).mp m))

theorem clean (η g : U) : Clean V η g ↔ Clean T (B.e η) (B.e g) := by
  unfold Clean
  apply B.forall_mem
  intro z
  constructor
  · rintro ⟨i,a,v,t,b,h⟩
    exact ⟨_,_,_,_,(B.through _ _).mp b,(B.triple _ _ _ _ _).mp h⟩
  rintro ⟨i,a,v,t,b,h⟩
  obtain ⟨⟨i,rfl⟩,⟨a,rfl⟩,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.triple_preimage h
  exact ⟨i,a,v,t,(B.through _ _).mpr b,(B.triple _ _ _ _ _).mpr h⟩

theorem total (η g : U) : Total V η g ↔ Total T (B.e η) (B.e g) := by
  constructor
  · intro r i h
    obtain ⟨i,rfl⟩ := B.through_preimage h
    obtain ⟨a,v,t,l⟩ := r _ ((B.through _ _).mpr h)
    exact ⟨_,_,_,(B.record _ _ _ _ _).mp l⟩
  intro r i h
  obtain ⟨a,v,t,l⟩ := r _ ((B.through _ _).mp h)
  obtain ⟨_,⟨a,rfl⟩,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage l
  exact ⟨a,v,t,(B.record _ _ _ _ _).mpr l⟩

theorem single (g i a v t : U) :
    Single V g i a v t ↔ Single T (B.e g) (B.e i) (B.e a) (B.e v) (B.e t) := by
  unfold Single
  apply B.forall_row
  intro x y z
  simp only [B.e.injective.eq_iff]

theorem limit (g i a : U) : Limit V g i a ↔ Limit T (B.e g) (B.e i) (B.e a) := by
  unfold Limit
  apply imp_congr (and_congr (not_congr (B.vacant _)) (not_congr (B.has_before _)))
  apply B.members_iff
  · intro x
    exact B.exists_mem _ fun _ => B.exists_row _ _ fun _ _ _ => B.mem _ _
  · rintro x ⟨_,_,b,_,_,s,q⟩
    obtain ⟨t,rfl⟩ := (B.record_preimage s).2.1
    exact B.down _ _ q

theorem defines (G : HeadData T) (b w s f p x : U) :
    Defines V (Truth.tests V) b w s f p x ↔
    Defines T (Truth.tests T) (B.e b) (B.e w) (B.e s) (B.e f) (B.e p) (B.e x) := by
  unfold Defines
  apply B.members_iff
  · intro y
    apply and_congr (B.mem _ _)
    apply B.exists_mem
    intro q
    exact and_congr (B.append G _ _ _) (B.entry _ _ _)
  exact fun _ h => B.down _ _ h.1

end Parse.Passage

namespace Truth
variable (H : HeadData V) (G : HeadData T) (e : U ↪ W)
    (mem : ∀ x y, Mem V x y ↔ Mem T (e x) (e y))
    (down : ∀ y z, Mem T z (e y) → ∃ x, e x = z)
    (w : e H.omega = G.omega)

include H G mem down w

theorem legal_absolute (b d f p : U) :
    Legal V (tests V) b d f p ↔ Legal T (tests T) (e b) (e d) (e f) (e p) := by
  let B := Parse.Bound.passage H G e mem down w
  apply and_congr (mem _ _)
  constructor
  · rintro ⟨n,m,u,s,t⟩
    exact ⟨_,_,(B.onDomain _ _).mp u,(B.succ _ _).mp s,B.well_up t⟩
  rintro ⟨n,m,u,s,t⟩
  obtain ⟨x,m,h,rfl,p⟩ := Parse.well_preimage H G e mem down w t
  obtain rfl := e.injective h
  obtain ⟨n,rfl⟩ := down _ _ ((s _).mpr (.inr rfl))
  exact ⟨n,m,(B.onDomain _ _).mpr u,(B.succ _ _).mpr s,p⟩

theorem legal_preimage {b d : U} {f p : W} (h : Legal T (tests T) (e b) (e d) f p) :
    ∃ x y, e x = f ∧ e y = p ∧ Legal V (tests V) b d x y := by
  obtain ⟨y,rfl⟩ := down _ _ h.1
  have a := h.2
  obtain ⟨_,_,_,_,q⟩ := a
  obtain ⟨x,_,rfl,_,_⟩ := Parse.well_preimage H G e mem down w q
  exact ⟨x,y,rfl,rfl,(legal_absolute H G e mem down w _ _ _ _).mpr h⟩

theorem def_absolute (a b d t : U) :
    Def V (tests V) a b d t ↔ Def T (tests T) (e a) (e b) (e d) (e t) := by
  let B := Parse.Bound.passage H G e mem down w
  have legal := legal_absolute H G e mem down w b d
  have decode := @legal_preimage U W V T H G e mem down w b d
  have defines := B.defines G b d t
  constructor
  · rintro ⟨u,z⟩
    constructor
    · intro x m
      obtain ⟨x,rfl⟩ := down _ _ m
      obtain ⟨f,p,l,q⟩ := u _ ((mem _ _).mpr m)
      exact ⟨_,_,(legal _ _).mp l,(defines _ _ _).mp q⟩
    intro f p l
    obtain ⟨f,p,rfl,rfl,h⟩ := decode l
    obtain ⟨x,r,q⟩ := z f p h
    exact ⟨_,(mem _ _).mp r,(defines _ _ _).mp q⟩
  · rintro ⟨u,z⟩
    constructor
    · intro x m
      obtain ⟨f,p,l,q⟩ := u _ ((mem _ _).mp m)
      obtain ⟨f,p,rfl,rfl,h⟩ := decode l
      exact ⟨_,_,h,(defines _ _ _).mpr q⟩
    intro f p l
    obtain ⟨x,r,q⟩ := z _ _ ((legal _ _).mp l)
    obtain ⟨x,rfl⟩ := down _ _ r
    exact ⟨_,(mem _ _).mpr r,(defines _ _ _).mpr q⟩

theorem successor_absolute (g i a : U) :
    Successor V (tests V) g i a ↔ Successor T (tests T) (e g) (e i) (e a) := by
  let B := Parse.Bound.passage H G e mem down w
  have r (j : U) := B.forall_row (P := Def V (tests V) a)
    (Q := Def T (tests T) (e a)) g j (def_absolute H G e mem down w a)
  constructor
  · intro s j l
    obtain ⟨j,rfl⟩ := down _ _ l.1
    exact (r j).mp (s _ ((B.before _ _).mpr l))
  intro s j l
  exact (r j).mpr (s _ ((B.before _ _).mp l))

theorem check_absolute (η g i a v t : U) :
    CheckRow V (tests V) η g i a v t ↔ CheckRow T (tests T) (e η) (e g) (e i) (e a) (e v) (e t) := by
  let B := Parse.Bound.passage H G e mem down w
  exact and_congr (B.through _ _) (and_congr (B.single _ _ _ _ _)
    (and_congr (row_absolute H G e mem down w _ _ _)
      (and_congr (imp_congr (B.vacant _) (B.vacant _))
        (and_congr (B.limit _ _ _) (successor_absolute H G e mem down w _ _ _)))))

theorem rows_absolute (η g : U) :
    Levels.Rows V (tests V) η g ↔ Levels.Rows T (tests T) (e η) (e g) := by
  let B := Parse.Bound.passage H G e mem down w
  have test := check_absolute H G e mem down w η g
  constructor
  · intro s i a v t h
    obtain ⟨⟨i,rfl⟩,⟨a,rfl⟩,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage h
    exact (test _ _ _ _).mp (s _ _ _ _ ((B.record _ _ _ _ _).mpr h))
  intro s i a v t h
  exact (test _ _ _ _).mpr (s _ _ _ _ ((B.record _ _ _ _ _).mp h))

theorem history_absolute (η g a : U) :
    Levels.History V (tests V) η g a ↔ Levels.History T (tests T) (e η) (e g) (e a) := by
  let B := Parse.Bound.passage H G e mem down w
  refine and_congr (B.ordinal _) (and_congr (B.clean _ _) (and_congr (B.total _ _)
    (and_congr (rows_absolute H G e mem down w _ _) ?_)))
  constructor
  · rintro ⟨v,t,m⟩
    exact ⟨_,_,(B.record _ _ _ _ _).mp m⟩
  rintro ⟨v,t,m⟩
  obtain ⟨_,_,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage m
  exact ⟨v,t,(B.record _ _ _ _ _).mpr m⟩

#print axioms legal_preimage
#print axioms def_absolute
#print axioms successor_absolute
#print axioms rows_absolute
#print axioms history_absolute

end Truth
end OmegaY.PTO.Gap.Thin
