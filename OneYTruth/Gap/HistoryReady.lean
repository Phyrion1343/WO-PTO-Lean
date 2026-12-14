import OneYTruth.Gap.TruthPlace

/-!
# A complete local construction of the checked history at one cutoff

The background level function supplies just the usual zero, limit
and two-sided Def equations. Its values need not be a graph object or
a parameter of the history scan. The only parameters used by that
scan are the search level and the cutoff. Only earlier certificates
are assumed to exist.

The first search level and its successor suffice for the strict past
and the new valuation domain, the second search level and its successor
suffice for the new truth table, and the last budget need only be closed
under ordered pairs and adjoining one element.
-/
namespace OmegaY.PTO.Gap.Thin.Levels.History
open Reduct Parse
variable {U : Type} {V : ℕ → U → U → Prop} {i j a d t b g r p q s z : U}

/-- A new record can be packed in any set closed under the two
finite operations, regardless of external standardness of the cutoff. -/
theorem Past.pack_closed (H : HeadData V) (o : Head.Ord V i) (h : Past V i g)
    (f : Fresh V i g a d t) (k : Closed V b) (mi : Mem V i b) (mg : Mem V g b)
    (ma : Mem V a b) (md : Mem V d b) (mt : Mem V t b) :
    ∃ u, Mem V u b ∧ Runs V i u a := by
  obtain ⟨n,x,e⟩ := k.pair _ _ md mt
  obtain ⟨m,y,l⟩ := k.pair _ _ ma x
  obtain ⟨w,v,c⟩ := k.pair _ _ mi y
  obtain ⟨u,m',k'⟩ := k.add _ _ mg v
  exact ⟨u,m',h.append H o f k' ⟨m,n,c,l,e⟩⟩

/-- The successor equation is imposed only when a row actually
satisfies the valuation and Tarski clauses. -/
structure Equation (V : ℕ → U → U → Prop) (L : U → U) (i : U) : Prop where
  empty : Vacant V i → Vacant V (L i)
  limit : (¬Vacant V i) ∧ (¬∃ j, Before V j i) →
    ∀ x, Mem V x (L i) ↔ ∃ j, Mem V j i ∧ Mem V x (L j)
  defn : ∀ j, Before V j i → ∀ d t, Truth.RowTest V (L j) d t →
    Levels.Def V (Truth.tests V) (L i) (L j) d t

def Earlier (V : ℕ → U → U → Prop) (L : U → U) (p i : U) :=
  ∀ j, Mem V j i → ∃ h, Mem V h p ∧ Runs V j h (L j)

variable {L : U → U}

theorem Earlier.supply (h : Earlier V L p i) : Supply V p i := by
  intro j m
  obtain ⟨k,b,r⟩ := h _ m
  exact ⟨_,_,b,r⟩

theorem Earlier.identify (H : HeadData V) (h : Earlier V L p i)
    (pool : Pool V p i g) (m : Mem V j i) (e : Row V g j a d t) : a = L j := by
  obtain ⟨k,b,r⟩ := h _ m
  obtain ⟨w,s,q⟩ := r.2.2.2.2
  have l := (pool.same H m b r (.inr rfl) _ _ _).mpr e
  exact ((r.2.2.2.1 _ _ _ _ q).2.1 _ _ _ l).1

theorem Equation.fresh (H : HeadData V) (eq : Equation V L i)
    (old : Earlier V L p i) (pool : Pool V p i g) (past : Past V i g)
    (now : Truth.RowTest V (L i) d t) : Fresh V i g (L i) d t := by
  refine ⟨now,eq.empty,?_,?_⟩
  · intro test x
    rw [eq.limit test x]
    constructor
    · rintro ⟨j,m,y⟩
      obtain ⟨a,d,t,r⟩ := past.2.1 _ m
      exact ⟨j,m,a,d,t,r,(old.identify H pool m r).symm ▸ y⟩
    rintro ⟨j,m,a,d,t,r,y⟩
    exact ⟨j,m,old.identify H pool m r ▸ y⟩
  intro j e a v s r
  have e' := old.identify H pool e.1 r
  subst a
  exact eq.defn j e v s (past.2.2 _ _ _ _ r).2.2.1

/-- Two transitive search levels with finite room at the top suffice.
The smaller level p is exposed to the induction hypothesis. -/
theorem build (H : HeadData V) (o : Head.Ord V i) (eq : Equation V L i)
    (old : Earlier V L p i)
    (small : Room V p) (first : Step V p q)
    (large : Truth.Partial.Space V r) (second : Step V r s)
    (w : Mem V H.omega p) (mi : Mem V i p) (ma : Mem V (L i) p)
    (up : ∀ z, Mem V z q → Mem V z r)
    (top : ∀ z, Mem V z s → Mem V z b) (closed : Closed V b) :
    ∃ k, Mem V k b ∧ Runs V i k (L i) := by
  have syn : Inside.Syntax V p := Inside.room_syntax H first.tr w small
  obtain ⟨g,mg,pool,past⟩ := first.past H w syn mi o old.supply
  obtain ⟨d,md,dom⟩ := first.valuations H (small.closed H) w ma
  obtain ⟨t,mt,row⟩ := Truth.placed H second large (up _ (first.sub H w))
    (up _ (first.sub H ma)) (up _ md) dom
  have all (x) (m : Mem V x q) := top x (second.sub H (up x m))
  exact past.pack_closed H o (eq.fresh H old pool past row) closed (all _ (first.sub H mi))
    (all _ mg) (all _ (first.sub H ma)) (all _ md) (top _ mt)

#print axioms Equation.fresh
#print axioms build
end OmegaY.PTO.Gap.Thin.Levels.History
