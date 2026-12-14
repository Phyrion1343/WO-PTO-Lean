import OneYTruth.Gap.NameCut

/-!
# From bounded name queries and arithmetic layouts to the literal theory

The supply clause ranges over all internal natural numbers. For
exhaustion use the outer coordinate of a representative's address.
All history tables used here belong to the name quotient.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)


def Layouts : Prop := ∀ n : Num P, ∃ d f b c s u t,
  Check.Layout P (k+1) n.val M.head.height d f M.head.omega b c s u t

theorem heights {n d f b c s u t : S.Obj}
    (layout : Check.Layout P (k+1) n M.head.height d f M.head.omega b c s u t) :
    Head.Ord P c ∧ Mem P M.head.height c := by
  obtain ⟨grid,_,⟨_,_,_,_,_,_,_,_,_,op⟩,_,sum,_,ticks⟩ := layout
  obtain ⟨w,v⟩ := PacketTower.word_exists M.head (k+1)
  obtain ⟨x,r⟩ := pair_exists M.head n w
  obtain ⟨i,p,_⟩ := grid.2.2.2.2.1 x ⟨n,w,r,.inr rfl,v⟩
  obtain ⟨l,y,z,_,_,m,q,_,h,_⟩ := ticks i ((grid.2.2.2.2.2.1 _).mpr ⟨x,p⟩)
  exact ⟨op.2.2.1,op.2.2.1.1 _ h _ (PacketTower.Stage.above M.head sum ⟨l,m,q⟩).1⟩

theorem supplied (u : M.Available) (vl : Constructible Truth.checks (part P))
    (layouts : M.Layouts) (n : Num P) :
    Packet Truth.checks P (k+1) false n.val M.head.height M.head.omega M.head.omega := by
  obtain ⟨d,f,b,c,s,g,t,h⟩ := layouts n
  obtain ⟨o,l⟩ := M.heights h
  exact ⟨d,f,b,c,s,g,t,h,M.top u vl o l _ (by simp)⟩

theorem exhausted (q : Query S C) (D : Digits C M.head.height) (u : M.Available)
    (vl : Constructible Truth.checks (part P)) (layouts : M.Layouts) (x : S.Obj) :
    ∃ n : Num P, Packet Truth.checks P (k+1) true n.val M.head.height M.head.omega x := by
  obtain ⟨i,⟨y,e,rfl⟩,_⟩ := S.born_exists M.rows.least x
  let n := M.nat (ofLex (S.stage y)).1
  obtain ⟨d,f,b,c,s,g,t,h⟩ := layouts n
  obtain ⟨o,l⟩ := M.heights h
  have r := M.cutoff q D (S.stage y) h.2.2.1
  refine ⟨n,d,f,b,c,s,g,t,h,M.top u vl o l _ ?_⟩
  rintro _ j rfl
  exact (M.level_show _ _).mpr ⟨y,(M.idx_mem _ _).mp r,e⟩

theorem present (q : Query S C) (gen : ∀ i, ∃ R, M.Generation i R ∧ C.Binary R)
    (old : ∀ x, Mem P (M.idx (setLast H (beginIndex H k) x)) M.head.height)
    (vl : Constructible Truth.checks (part P)) (ac : Graph.Choice (part P))
    (hc : Graph.HC (part P)) (no : ¬∃ f, Graph.Surj P f M.head.omega M.head.height)
    (layouts : M.Layouts) : Nonempty (Thin.Model true k P) := by
  obtain ⟨D⟩ := M.digits q old
  have u := M.available q gen
  exact ⟨⟨M.head,ac,hc,vl,no,M.supplied u vl layouts,fun _ => M.exhausted q D u vl layouts⟩⟩

#print axioms supplied
#print axioms exhausted
#print axioms present
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
