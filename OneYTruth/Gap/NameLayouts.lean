import OneYTruth.Gap.NameTickEnd

/-!
# The literal arithmetic packets of the name model

Both clock graphs are sets of the target. Each interval is computed
from a pair of global charts and each initial segment is cut out
inside the target. This includes the last interval when d is a
successor. The simultaneous strict bound is the original power cut.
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

open Tick
variable {d b s w c : S.Obj}

theorem ticks (mul : Thin.Index.Times P M.head.omega d b)
    (sum : Thin.Index.Plus P s b w) (oc : Head.Ord P c) (m : Mem P w c) :
    ∃ u t, (Graph.OnDomain P u d ∧ Graph.OnDomain P t d) ∧
      Check.Ticks P d M.head.omega c s u t := by
  obtain ⟨A⟩ := PacketTower.chart mul
  obtain ⟨B⟩ := PacketTower.chart sum
  obtain ⟨z,mz,e⟩ := PacketTower.zero M.head
  obtain ⟨o,h⟩ := PacketTower.one M.head
  have up (y) (t : Levels.Through P w y) : Mem P y c :=
    t.elim (fun v => oc.1 _ m _ v) (fun p => p.symm ▸ m)
  have endpt (i y) (t : Cut A B z o i y) : Levels.Through P w y := by
    obtain ⟨x,k⟩ := locate A B t.1 mz h
    obtain ⟨v,p,q⟩ := bound M.head A B k e h mul.2.1
    exact cut_unique M.head A B q t ▸ p
  obtain ⟨u,p⟩ := M.plot (a := d) (b := w) (visit_def M.head A B z o)
    (fun _ _ v => ⟨(typed A B v).1,(typed A B v).2.2⟩)
  obtain ⟨t,q⟩ := M.plot (a := d) (b := c) (cut_def M.head A B z o)
    (fun i y v => ⟨v.1,up y (endpt i y v)⟩)
  refine ⟨u,t,⟨p.onDomain M.head (fun _ _ v => (typed A B v).1) ?_,
    q.onDomain M.head (fun _ _ v => v.1) ?_⟩,?_⟩
  · intro i mi
    obtain ⟨x,v⟩ := locate A B mi mz h
    exact ⟨x,v,fun y r => (same M.head A B r v).1.mpr ⟨rfl,rfl⟩⟩
  · intro i mi
    obtain ⟨x,v⟩ := locate A B mi mz h
    obtain ⟨y,_,r⟩ := bound M.head A B v e h mul.2.1
    exact ⟨y,r,fun _ l => cut_unique M.head A B l r⟩
  intro i mi
  obtain ⟨x,v⟩ := locate A B mi mz h
  obtain ⟨y,my,r⟩ := bound M.head A B v e h mul.2.1
  obtain ⟨l,a⟩ := span M.head A B v r e h
  have n := (p.entry M.head _ _).mpr v
  have s := M.stretch a l mul.1 (Levels.Through.ord B.ord my)
  obtain ⟨u,b,d⟩ := v
  exact ⟨u,x,y,n,(q.entry M.head _ _).mpr r,cut_product M.head A mul.1 mul.2.1 b e,
    cut_sum M.head B sum.1 sum.2.1 d h,s,oc.1 _ m _ (B.clean.typed d).2,up y my⟩

theorem layouts (q : Query S C) (D : M.FullDigits) : M.Layouts := by
  intro n
  obtain ⟨d,a,j,p,e,f,r,m,⟨F⟩⟩ := M.length_exists q D n
  have len : Check.Length P (k+1) n.val M.head.height d := ⟨a,j,p,e,f,r,m⟩
  obtain ⟨g,h⟩ := M.grid (PairLex.member_ord (omega_ord M.head)
    ((M.head.numbers _).mp n.property)) M.head.height_ord len
  obtain ⟨b,c,cut⟩ := M.cut_exists q D n
  obtain ⟨l,z,u⟩ := M.margins q D n cut f F m
  have oc : Head.Ord P c := by
    obtain ⟨_,_,_,_,_,_,_,_,_,op⟩ := cut
    exact op.2.2.1
  obtain ⟨s,w,y,sum,mul,op,v⟩ := M.clock_bounds q D h.2.2.1 z
  have my := v.down M.head (M.ord_idx _) op.2.2.1.1 oc u
  obtain ⟨f,t,j⟩ := M.ticks mul op oc my
  have lower : Mem P (M.idx (gate H k l)) c := by
    have t : cast H l < cast H (bump H l) := bump_gt H _
    exact oc.1 _ u _ ((M.idx_mem _ _).mpr ((before_gate H).mpr
      (t.trans (show cast H (bump H l) < cast H (bump H (bump H l)) from bump_gt H _))))
  exact ⟨d,g,b,c,s,f,t,h,len,cut,z.down M.head (M.ord_idx _) h.2.2.1.1 oc lower,sum,j⟩

theorem present_full (q : Query S C) (D : Copy C M.head)
    (gen : ∀ i, ∃ R, M.Generation i R ∧ C.Binary R)
    (vl : Constructible Truth.checks (part V)) (ac : Graph.Choice (part V))
    (hc : Graph.HC (part V)) (no : ¬∃ f, Graph.Surj V f H.omega H.height) :
    Nonempty (Thin.Model true k P) :=
  M.present_copy q D gen vl ac hc no (M.layouts q (M.heights_iff q D))

#print axioms ticks
#print axioms layouts
#print axioms present_full
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
