import OneYTruth.Gap.NameVal

/-! A single unfolding of the two Tarski clauses. This lemma does not
use an induction principle. It transports the atomic tests and both
kinds of assignment extension along the old-part embedding. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open Reduct Function OldSyntax NameCode BoundedDef HullTriangle
open Parse (Node Well)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {S : Names.System (Index H k) (Symbol H k)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
    {M : Model H k S P} {D : Copy C M.head}
    {i : Index H k} {n m d j : Num V} {f g p q a b : Old V}
    {R : Num V → Num V → Old V → Old V → Prop}
    {s t : Symbol H k} {v w x y z : S.Obj} {Γ : Set (X → U)}

theorem Rep.atom (a : Rep D i n g v) (b : Bool) :
    Atom H g p (fun x y : Symbol H k =>
      if b then S.mem (S.name x) (S.name y) else S.name x = S.name y) ↔
      Truth.Atom P b (send D p) v := by
  constructor
  · rintro ⟨j,m,h,s,t,u,w,r⟩
    refine ⟨_,_,_,_,((passage D).pair _ _ _).mp h,a.entry u,a.entry w,?_⟩
    rwa [M.rows.member]
  rintro ⟨x,y,z,w,t,u,l,r⟩
  obtain ⟨j,rfl,jl⟩ := slot_member D (a.dom.domain u)
  obtain ⟨m,rfl,ml⟩ := slot_member D (a.dom.domain l)
  obtain ⟨s,_,q⟩ := a.low.low j jl
  obtain ⟨t',_,q'⟩ := a.low.low m ml
  obtain rfl := a.dom.single u (a.entry q)
  obtain rfl := a.dom.single l (a.entry q')
  rw [M.rows.member] at r
  exact ⟨_,_,((passage D).pair _ _ _).mpr t,_,_,q,q',r⟩

theorem Rep.bridge (a : Rep D i n g v) (st : S.stage = Prod.fst)
    {B : S.Obj → S.Obj → Prop}
    (h : ∀ m p q w, Child (part V) f p → Rep D i m q w →
      (Sat H i R m p q ↔ B (send D p) w)) :
    Clause H i n f g (fun x y => S.name x = S.name y)
      (fun x y => S.mem (S.name x) (S.name y)) (Sat H i R) ↔
      HeadClock.Eval P (M.level i) B (send D f) v (slot D n) := by
  let F := passage D
  have lift {p : Old V} {u : ℕ} (l : Node (part V) f (pos H n) u p) :
      Node P (send D f) (slot D n) u (send D p) := (F.node _ _ _ _).mp l
  have lower {t : S.Obj} {u : ℕ} (l : Node P (send D f) (slot D n) u t) :
      ∃ p, send D p = t ∧ Node (part V) f (pos H n) u p := by
    obtain ⟨p,e⟩ := (F.payload (f:=f) l).2
    exact ⟨_,e,(F.node _ _ _ _).mpr (e.symm ▸ l)⟩
  constructor
  · rintro ⟨p,s⟩
    refine ⟨send D p,?_⟩
    rcases s with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,x,y,t,u,w⟩|⟨l,s,b,q,t,u⟩
    · exact .inl ⟨lift l,(a.atom false).mp r⟩
    · exact .inr (.inl ⟨lift l,(a.atom true).mp r⟩)
    · exact .inr (.inr (.inl ⟨lift l,mt (h _ _ _ _ (child_neg l) a).mpr r⟩))
    · exact .inr (.inr (.inr (.inl ⟨lift l,_,_,(F.pair _ _ _).mp t,
        (h _ _ _ _ (child_left l t) a).mp u,(h _ _ _ _ (child_right l t) a).mp w⟩)))
    obtain ⟨_,w,t',e,c⟩ := a.append st b
    obtain rfl := t.unique t'
    exact .inr (.inr (.inr (.inr ⟨lift l,_,_,name_lt M st b,e,(h _ _ _ _ (child_ex l) c).mp u⟩)))
  rintro ⟨p,s⟩
  rcases s with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,x,y,t,u,w⟩|⟨l,z,w,b,t,u⟩
  · obtain ⟨p,rfl,l'⟩ := lower l
    exact ⟨_,.inl ⟨l',(a.atom false).mpr r⟩⟩
  · obtain ⟨p,rfl,l'⟩ := lower l
    exact ⟨_,.inr (.inl ⟨l',(a.atom true).mpr r⟩)⟩
  · obtain ⟨p,rfl,l'⟩ := lower l
    exact ⟨_,.inr (.inr (.inl ⟨l',mt (h _ _ _ _ (child_neg l') a).mp r⟩))⟩
  · obtain ⟨p,rfl,l'⟩ := lower l
    obtain ⟨⟨x',rfl⟩,⟨y',rfl⟩⟩ := F.coords (z:=p) t
    have t' := (F.pair p x' y').mpr t
    exact ⟨_,.inr (.inr (.inr (.inl ⟨l',_,_,t',
      (h _ _ _ _ (child_left l' t') a).mpr u,(h _ _ _ _ (child_right l' t') a).mpr w⟩)))⟩
  obtain ⟨p,rfl,l'⟩ := lower l
  obtain ⟨s,c,rfl⟩ := to_name M st b
  obtain ⟨q,d,_⟩ := a.low.append c
  exact ⟨_,.inr (.inr (.inr (.inr ⟨l',s,c,q,d,
    (h _ _ _ _ (child_ex l') (a.keeps st c d t)).mpr u⟩)))⟩

#print axioms Rep.bridge
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
