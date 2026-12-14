import OneYTruth.Gap.SetTreeOrdinal

/-!
# Transitivity, monotonicity and ordinal trace of constructible levels

The successor step works for the empty base as well. In that case
a legal definition over the empty tuple suffices, since its extension
has no members.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

open Parse
variable {r x y : Obj A}

theorem extend_empty (h : RowTest (V A) a d t)
    (u : Levels.Def (V A) (tests (V A)) b a d t)
    (e : ∀ x, ¬mem x a) : mem a b := by
  obtain ⟨v,n,w,l,p⟩ := start h
  obtain ⟨m,r,s⟩ := Fixed.finite_succ p
  obtain ⟨f,k,_⟩ := Fixed.represent h (.eq 0 0) m s
    (fun _ => n) (fun _ => (r _).mpr (.inr rfl))
  obtain ⟨z,a',o⟩ := u.2 f v ⟨w,n,m,l,r,k⟩
  have eq : z = a := ext fun x =>
    iff_of_false (fun m => e _ ((o _).mp m).1) (e _)
  exact eq ▸ a'

theorem extend_param (h : RowTest (V A) a d t)
    (u : Levels.Def (V A) (tests (V A)) b a d t)
    (m : mem i a) {p : Formula} (s : Matrix false p) :
    ∃ g, mem g b ∧ ∀ z, mem z g ↔ ∃ x : Inside (V A) a, x.val = z ∧
        EdgeCode.Sat (inner (V A) a) p (singletonEnv x ⟨i,m⟩) := by
  refine Fixed.comprehension h u _ (fun _ => ⟨i,m⟩) ?_ s
  intro j _
  by_cases e : j = 8
  · exact .inr fun _ => by simp [singletonEnv,e]
  exact .inl fun _ => by simp [singletonEnv,e]

theorem extend_self (h : RowTest (V A) a d t)
    (u : Levels.Def (V A) (tests (V A)) b a d t) : mem a b := by
  by_cases v : ∃ i, mem i a
  · obtain ⟨i,m⟩ := v
    obtain ⟨g,l,s⟩ := extend_param h u m (.eq 0 0)
    have e : g = a := ext fun z => (s _).trans
      ⟨fun ⟨q,r,_⟩ => r ▸ q.property,fun p => ⟨⟨z,p⟩,rfl,rfl⟩⟩
    exact e ▸ l
  exact extend_empty h u (fun _ m => v ⟨_,m⟩)

theorem extend_old (h : RowTest (V A) a d t)
    (u : Levels.Def (V A) (tests (V A)) b a d t)
    (tr : Trans a) (m : mem x a) : mem x b := by
  obtain ⟨g,l,s⟩ := extend_param h u m (.mem 0 8)
  have e : g = x := ext fun z => (s _).trans
    ⟨fun ⟨q,r,f⟩ => r ▸ f,fun p => ⟨⟨z,tr _ m _ p⟩,rfl,p⟩⟩
  exact e ▸ l

theorem extend_trace (h : RowTest (V A) a d t)
    (u : Levels.Def (V A) (tests (V A)) b a d t)
    (tr : Trans a) (r : ∀ z, mem z i ↔ mem z a ∧ Ord z) : mem i b := by
  by_cases v : ∃ j, mem j a
  · obtain ⟨j,m⟩ := v
    obtain ⟨g,l,s⟩ := extend_param h u m FormulaOrdinal
    have e : g = i := by
      apply ext
      intro z
      rw [s,r]
      constructor
      · rintro ⟨x,rfl,k⟩
        exact ⟨x.property,(inside_ord tr x).mp
          ((Head.ord_real 0 (by decide) (by decide) (by decide)).mp k)⟩
      rintro ⟨p,o⟩
      exact ⟨⟨z,p⟩,rfl,(Head.ord_real 0 (by decide) (by decide) (by decide)).mpr
        ((inside_ord tr ⟨z,p⟩).mpr o)⟩
    exact e ▸ l
  have e : i = a := ext fun z => (r z).trans (and_iff_left_of_imp
    (fun m => (v ⟨z,m⟩).elim))
  exact e.symm ▸ extend_self h u

def Right (i a : Obj A) := Trans a ∧ ∀ z, mem z i ↔ mem z a ∧ Ord z

def Nested (i a : Obj A) := ∀ j, mem j i → ∀ b v w, Stage j b v w →
    mem b a ∧ ∀ z, mem z b → mem z a

theorem right_def (h : Expr Γ p) (s : Expr Γ q) :
    Def A Γ (fun x => Right (p x) (q x)) := by
  refine s.transitive.and (allObj ?_)
  intro Y Δ π m z e
  exact (e.expr.mem (h.comp m)).iff ((e.expr.mem (s.comp m)).and e.expr.ordinal)

theorem nested_def (h : Expr Γ p) (s : Expr Γ q) :
    Def A Γ (fun x => Nested (p x) (q x)) := by
  refine allObj ?_
  intro Y Δ π m j l
  refine (l.expr.mem (h.comp m)).imp (allObj ?_)
  intro Z Θ ρ n b k
  refine allObj ?_
  intro T Λ τ w v r
  refine allObj ?_
  intro S Ξ σ d u f
  let t := w.trans d
  let e := n.trans t
  let x := s.comp (m.trans e)
  let y := k.expr.comp t
  exact (stage_def (l.expr.comp e) y (r.expr.comp d) f.expr).imp
    ((y.mem x).and (y.subset x))

theorem at_next (k : Stage i a d t) (s : Stage j b v w)
    (n : Levels.Before (V A) j i) (r : Right j b) (l : Nested j b) :
    Right i a ∧ Nested i a := by
  have e := k.successor n s
  have p {x} (m : mem x b) := extend_old s.truth e r.1 m
  have sub (x) (m : mem x a) (y) (h : mem y x) : mem y b := by
    obtain ⟨_,_,_,q⟩ := e.1 _ m
    exact ((q _).mp h).1
  refine ⟨⟨fun x m y h => p (sub _ m _ h),fun z => ?_⟩,?_⟩
  · rw [before_mem n k.ord]
    constructor
    · rintro (m|rfl)
      · exact ⟨p ((r.2 _).mp m).1,((r.2 _).mp m).2⟩
      exact ⟨extend_trace s.truth e r.1 r.2,s.ord⟩
    rintro ⟨m,o⟩
    by_cases t : mem z b
    · exact .inl ((r.2 _).mpr ⟨t,o⟩)
    exact .inr (ordinal_mem o s.ord (fun u h =>
      (r.2 _).mpr ⟨sub _ m _ h,member_ord o h⟩) (fun h => t ((r.2 _).mp h).1))
  intro u m z q f h
  rcases n.2 _ m with y|rfl
  · obtain ⟨m₀,s⟩ := l _ y _ _ _ h
    exact ⟨p m₀,fun _ t => p (s _ t)⟩
  obtain ⟨rfl,rfl,rfl⟩ := s.unique h
  exact ⟨extend_self s.truth e,fun _ m => p m⟩

theorem at_limit (k : Stage i a d t) (n : ¬∃ j, Levels.Before (V A) j i)
    (prev : ∀ j, mem j i → ∀ b v w, Stage j b v w → Right j b ∧ Nested j b) :
    Right i a ∧ Nested i a := by
  have up {j} (m : mem j i) : ∃ z, mem z i ∧ mem j z := by
    by_contra h
    apply n
    refine ⟨j,m,fun z w => ?_⟩
    rcases compare z j (member_ord k.ord w) (member_ord k.ord m) with r|e|l
    · exact .inl r
    · exact .inr e
    exact (h ⟨z,w,l⟩).elim
  refine ⟨⟨?_,fun z => ?_⟩,?_⟩
  · intro x m y h
    obtain ⟨j,l,b,v,w,s,r⟩ := (k.limit n x).mp m
    exact (k.limit n _).mpr ⟨j,l,b,v,w,s,(prev _ l _ _ _ s).1.1 _ r _ h⟩
  · constructor
    · intro m
      obtain ⟨j,l,r⟩ := up m
      obtain ⟨b,v,w,s⟩ := k.down l
      obtain ⟨p,o⟩ := ((prev _ l _ _ _ s).1.2 _).mp r
      exact ⟨(k.limit n _).mpr ⟨_,l,_,_,_,s,p⟩,o⟩
    rintro ⟨p,o⟩
    obtain ⟨j,l,b,v,w,s,r⟩ := (k.limit n z).mp p
    exact k.ord.1 _ l _ (((prev _ l _ _ _ s).1.2 _).mpr ⟨r,o⟩)
  intro j m b v w s
  obtain ⟨z,l,r⟩ := up m
  obtain ⟨x,y,t,q⟩ := k.down l
  exact ⟨(k.limit n _).mpr ⟨_,l,_,_,_,q,((prev _ l _ _ _ q).2 _ r _ _ _ s).1⟩,
    fun _ u => (k.limit n _).mpr ⟨_,m,_,_,_,s,u⟩⟩

theorem levels : ∀ i a d t : Obj A, Stage i a d t → Right i a ∧ Nested i a := by
  let P (i : Obj A) := ∀ a d t, Stage i a d t → Right i a ∧ Nested i a
  have p : Property P := by
    intro X Γ i l
    refine allObj ?_
    intro Y Δ π m a k
    refine allObj ?_
    intro Z Θ ρ n d h
    refine allObj ?_
    intro T Λ τ w t f
    let e := n.trans w
    let α := l.comp (m.trans e)
    let β := k.expr.comp e
    exact (stage_def α β (h.expr.comp w) f.expr).imp
      ((right_def α β).and (nested_def α β))
  refine Property.induct (P := P) p ?_
  intro i prev a d t s
  by_cases x : ∃ j, Levels.Before (V A) j i
  · obtain ⟨j,l⟩ := x
    obtain ⟨b,v,w,h⟩ := s.down l.1
    obtain ⟨r,k⟩ := prev _ l.1 _ _ _ h
    exact at_next s h l r k
  exact at_limit s x prev

theorem Stage.trans (s : Stage i a d t) : Trans a := (levels _ _ _ _ s).1.1

theorem Stage.trace (s : Stage i a d t) (z) : mem z i ↔ mem z a ∧ Ord z :=
  (levels _ _ _ _ s).1.2 z

theorem Stage.nested (s : Stage i a d t) (h : Stage j b v w) (m : mem j i) :
    mem b a ∧ ∀ z, mem z b → mem z a := (levels _ _ _ _ s).2 _ m _ _ _ h

theorem Stage.next (s : Stage i a d t) :
    ∃ j b v w, Stage j b v w ∧ Levels.Before (V A) i j ∧ Levels.Def (V A) (tests (V A)) b a d t := by
  obtain ⟨j,o,h⟩ := ordinal_next s.ord
  obtain ⟨b,v,w,k⟩ := stage o
  exact ⟨j,b,v,w,k,h,k.successor h s⟩

#print axioms levels

end Build

end OmegaY.PTO.Gap.SetTree
