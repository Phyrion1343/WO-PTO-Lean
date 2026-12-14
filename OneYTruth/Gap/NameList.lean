import OneYTruth.Gap.NameCode

/-! Internal finite words. No external induction on the length is
used. Every read is a graph lookup, including the last position
of a word of nonstandard successor length. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameCode
open Reduct Function OldDef
attribute [local instance] indexOrder
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
  {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {π : Arr Y X}

open OneY.PairPTO.ACA.Second Formula

def pos (H : HeadData V) (i : Num V) := obj H (cast H i)

def Read (H : HeadData V) (g : Old V) (i : Num V) (s : Symbol H k) :=
  Graph.Entry (part V) g (pos H i) (pack H s)

structure ListOf (H : HeadData V) (b : Index H k) (n : Num V) (g : Old V) : Prop where
  dom : Graph.OnDomain (part V) g (pos H n)
  low : ∀ i : Num V, cast H i < cast H n → ∃ s : Symbol H k, s.1 < b ∧ Read H g i s

variable {b c : Index H k} {n i j : Num V} {g f z : Old V} {s t : Symbol H k}

theorem pos_inj : Injective (pos H) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : Old V => x.val) h)

theorem pos_mem (H : HeadData V) (i : Num V) {x : Old V}
    (m : Mem (part V) x (pos H i)) : ∃ j, pos H j = x ∧ cast H j < cast H i := by
  have e : Mem (part V) x (obj H (omega H)) := (ord H (omega H)).1 (pos H i) (num_lt_omega H i) _ m
  exact ⟨⟨x.val,(H.numbers _).mpr e⟩,rfl,m⟩

theorem pos_bump (H : HeadData V) (n : Num V) : Check.Succ (part V) (pos H n) (pos H (bump H n)) := by
  unfold pos
  rw [bump_cast]
  exact succ H _

theorem adjoin (H : HeadData V) (a b : Old V) :
    ∃ z, ∀ u, Mem (part V) u z ↔ Mem (part V) u a ∨ u = b := by
  obtain ⟨s,p⟩ := Image.double H.model b b
  obtain ⟨d,h⟩ := Image.double H.model a s
  have q := H.model.union (fun _ => d) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,update_self,update_of_ne] at q
  obtain ⟨z,l⟩ := q
  refine ⟨z,fun u => (l _).trans ?_⟩
  change (∃ v, Mem (part V) v d ∧ Mem (part V) u v) ↔ _
  constructor
  · rintro ⟨v,m,r⟩
    rcases (h _).mp m with rfl|rfl
    · exact .inl r
    exact .inr (((p _).mp r).elim id id)
  rintro (m|rfl)
  · exact ⟨a,(h _).mpr (.inl rfl),m⟩
  exact ⟨s,(h _).mpr (.inr rfl),(p _).mpr (.inl rfl)⟩

namespace ListOf

theorem nil (H : HeadData V) (b : Index H k) : ListOf H b (zNum H) (obj H (zero H)) := by
  have emp (v) : ¬ Mem (part V) v (pos H (zNum H)) := empty H _
  exact ⟨⟨fun _ h => (empty H _ h).elim,fun _ h => (emp _ h).elim⟩,fun i l => (emp (pos H i) l).elim⟩

theorem widen (a : ListOf H b n g) (h : b ≤ c) : ListOf H c n g :=
  ⟨a.dom,fun i l => by
    obtain ⟨s,m,r⟩ := a.low i l
    exact ⟨s,m.trans_le h,r⟩⟩

theorem index (a : ListOf H b n g) (d : Read H g i s) : cast H i < cast H n := a.dom.domain d

theorem unique (a : ListOf H b n g) (d : Read H g i s) (e : Read H g i t) : s = t :=
  pack_inj H _ (a.dom.single d e)

theorem before (a : ListOf H b n g) (d : Read H g i s) : s.1 < b := by
  obtain ⟨t,l,m⟩ := a.low i (a.index d)
  exact a.unique m d ▸ l

theorem length {m : Num V} (a : ListOf H b n g) (e : ListOf H c m g) : n = m := by
  apply pos_inj (H:=H)
  apply Image.ext H.model
  intro u
  constructor
  · intro l
    obtain ⟨_,p,_⟩ := a.dom.2 _ l
    exact e.dom.domain p
  intro l
  obtain ⟨_,p,_⟩ := e.dom.2 _ l
  exact a.dom.domain p

theorem repr (a : ListOf H b n g) (z : Old V) :
    Mem (part V) z g ↔ ∃ i, ∃ s : Symbol H k, Read H g i s ∧ z = pair H (pos H i) (pack H s) := by
  constructor
  · intro m
    obtain ⟨u,y,l,p⟩ := a.dom.1 _ m
    obtain ⟨i,rfl,q⟩ := pos_mem H _ l
    obtain ⟨s,_,r⟩ := a.low i q
    obtain rfl := a.dom.single ⟨_,m,p⟩ r
    exact ⟨i,s,r,(pair_eq.mpr p).symm⟩
  rintro ⟨i,s,⟨z,m,p⟩,rfl⟩
  rwa [pair_eq.mpr p]

theorem ext (a : ListOf H b n g) (e : ListOf H c n f)
    (same : ∀ i (s : Symbol H k), Read H g i s → Read H f i s) : g = f := by
  apply Image.ext H.model
  intro z
  rw [a.repr,e.repr]
  constructor
  · exact fun ⟨i,s,p,h⟩ => ⟨_,_,same i s p,h⟩
  rintro ⟨i,s,p,h⟩
  obtain ⟨t,_,q⟩ := a.low i (e.index p)
  obtain rfl := e.unique p (same i t q)
  exact ⟨i,s,q,h⟩

end ListOf

def Push (H : HeadData V) (g : Old V) (n : Num V) (s : Symbol H k) (f : Old V) :=
  ∀ z, Mem (part V) z f ↔ Mem (part V) z g ∨ z = pair H (pos H n) (pack H s)

theorem Push.entry (p : Push H g n s f) (x y : Old V) :
    Graph.Entry (part V) f x y ↔ Graph.Entry (part V) g x y ∨ x = pos H n ∧ y = pack H s := by
  constructor
  · rintro ⟨z,m,h⟩
    rcases (p z).mp m with l|rfl
    · exact .inl ⟨z,l,h⟩
    exact .inr (h.injective (pair_spec _ _ _))
  rintro (⟨z,m,h⟩|⟨rfl,rfl⟩)
  · exact ⟨z,(p _).mpr (.inl m),h⟩
  exact ⟨_,(p _).mpr (.inr rfl),pair_spec _ _ _⟩

theorem Push.read (p : Push H g n s f) (i : Num V) (t : Symbol H k) :
    Read H f i t ↔ Read H g i t ∨ i = n ∧ t = s :=
  (p.entry _ _).trans (or_congr Iff.rfl (and_congr pos_inj.eq_iff (pack_inj H _).eq_iff))

theorem Push.unique (p : Push H g n s f) (q : Push H g n s z) : f = z :=
  Image.ext H.model fun u => (p u).trans (q u).symm

theorem Push.keeps (p : Push H g n s f) (a : ListOf H b n g) (l : s.1 < b) :
    ListOf H b (bump H n) f := by
  have succ := pos_bump H n
  have no (y) (h : Graph.Entry (part V) g (pos H n) y) : False :=
    (lt_irrefl (cast H n)) (a.dom.domain h)
  constructor
  · constructor
    · intro z m
      rcases (p _).mp m with old|rfl
      · obtain ⟨u,v,m,h⟩ := a.dom.1 z old
        exact ⟨u,v,(succ _).mpr (.inl m),h⟩
      exact ⟨_,_,(succ _).mpr (.inr rfl),pair_spec _ _ _⟩
    intro x e
    rcases (succ _).mp e with h|rfl
    · obtain ⟨y,m,u⟩ := a.dom.2 _ h
      refine ⟨_,(p.entry _ _).mpr (.inl m),fun z t => ?_⟩
      rcases (p.entry _ _).mp t with h|⟨rfl,_⟩
      · exact u _ h
      exact (no _ m).elim
    refine ⟨_,(p.entry _ _).mpr (.inr ⟨rfl,rfl⟩),fun z t => ?_⟩
    exact ((p.entry _ _).mp t |>.resolve_left (no z)).2
  intro i h
  rcases (succ (pos H i)).mp h with d|e
  · obtain ⟨t,l,r⟩ := a.low i d
    exact ⟨t,l,(p.read _ _).mpr (.inl r)⟩
  exact ⟨s,l,(p.read _ _).mpr (.inr ⟨pos_inj e,rfl⟩)⟩

theorem ListOf.append (a : ListOf H b n g) (l : s.1 < b) :
    ∃ f, Push H g n s f ∧ ListOf H b (bump H n) f := by
  obtain ⟨f,p⟩ := adjoin H g (pair H (pos H n) (pack H s))
  exact ⟨f,p,Push.keeps p a l⟩

#print axioms ListOf.append
end OmegaY.PTO.Gap.Thin.HeadClock.NameCode
