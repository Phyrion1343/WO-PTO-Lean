import OneYTruth.Gap.NameTruth

/-! Generation of late rows, including the malformed-code case.
The invalid-code fallback is the one-variable formula x ∈ x, which
selects nothing by regularity in the represented model. -/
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

theorem diagonal (H : HeadData V) :
    ∃ f p, Well (part V) f (pos H (bump H (zNum H))) ∧
      Node (part V) f (pos H (bump H (zNum H))) 1 p ∧
      Graph.Pair (part V) p (pos H (zNum H)) (pos H (zNum H)) := by
  let z := pos H (zNum H)
  let b := pos H (bump H (zNum H))
  let p := pair H z z
  let x := pair H b (pair H b p)
  have l : Mem (part V) z b := (pos_bump H _ _).mpr (.inr rfl)
  have h : Node (part V) x b 1 p :=
    ⟨_,b,pair_spec _ _ _,pair_spec _ _ _,z,empty H,pos_bump H _⟩
  have u : Parse.FiniteOrd (part V) b :=
    fun w t => H.omega_head.2 w t b ((H.numbers _).mp (bump H (zNum H)).property)
  obtain ⟨d,q⟩ := Image.double H.model x x
  refine ⟨x,p,⟨⟨_,pair_spec _ _ _⟩,d,(q x).mpr (.inl rfl),?_⟩,h,pair_spec _ _ _⟩
  intro a m
  obtain rfl := ((q a).mp m).elim id id
  exact ⟨b,p,u,.inl ⟨.inr h,z,z,pair_spec _ _ _,l,l⟩⟩

variable (D)

theorem no_select (r : SatRead H i R) (h : NameRead S C)
    (st : S.stage = Prod.fst) (c : Realizes S i R) :
    ∃ x v, Legal P (M.level i) x v ∧
      ∀ s : Symbol H k, s.1 < i → ¬Select P (Lift D i R) x v (S.name s) := by
  obtain ⟨f,p,w,l,t⟩ := diagonal H
  obtain ⟨v,a⟩ := to_value D h st (ListOf.nil H i)
  refine ⟨_,_,old_legal D st a w,?_⟩
  intro s y z
  obtain ⟨q,u,b⟩ := (a.select h r st c y).mp z
  have e := (u.read _ _).mpr (.inr ⟨rfl,rfl⟩)
  have bad := (Computes.member c w (u.keeps a.low y) l t e e).mp b
  exact Canonical.irreflexive M.head (S.name s) (M.rows.member.symm ▸ bad)

theorem represent (r : SatRead H i R) (h : NameRead S C)
    (st : S.stage = Prod.fst) (c : Realizes S i R)
    (child : ∀ x y, S.child y (i,x) ↔ LateChild H i R x y)
    (e : Graph.Pair (part V) a f g) (l : Rep D i n g v)
    (w : Well (part V) f (pos H (bump H n))) :
    Model.Describes S P i (Lift D i R) (send D f) v (i,a) := by
  intro y
  rw [child,LateChild,st]
  apply and_congr_right
  intro lt
  rw [l.select h r st c lt]
  constructor
  · rintro ⟨m,x,u,p,s,_,t⟩
    obtain ⟨rfl,rfl⟩ := e.injective p
    obtain rfl := l.low.length s
    exact t
  exact fun t => ⟨n,f,g,e,l.low,w,t⟩

theorem generation (st : S.stage = Prod.fst)
    (h : NameRead S C) (r : SatRead H i R) (c : Realizes S i R)
    (child : ∀ x y, S.child y (i,x) ↔ LateChild H i R x y) :
    M.Generation i (Lift D i R) := by
  refine ⟨correct D h r st c,?_,?_⟩
  · rintro ⟨b,x⟩ e
    rw [st] at e
    change b = i at e
    subst b
    by_cases existsCode : ∃ n f g, Graph.Pair (part V) x f g ∧ ListOf H i n g ∧
        Well (part V) f (pos H (bump H n))
    · obtain ⟨n,f,g,d,l,w⟩ := existsCode
      obtain ⟨v,t⟩ := to_value D h st l
      exact ⟨_,_,old_legal D st t w,represent D r h st c child d t w⟩
    obtain ⟨f,v,l,t⟩ := no_select D r h st c
    refine ⟨f,v,l,fun y => ?_⟩
    rw [child,st]
    exact iff_of_false (fun ⟨_,n,a,g,p,q,w,_⟩ => existsCode ⟨n,a,g,p,q,w⟩) (fun ⟨b,z⟩ => t y b z)
  intro x v l
  obtain ⟨n,f,g,rfl,w,t⟩ := legal_old D h st l
  exact ⟨_,by rw [st],represent D r h st c child (pair_spec H f g) t w⟩

include D in
theorem certificate (st : S.stage = Prod.fst)
    (h : NameRead S C) (r : SatRead H i R) (c : Realizes S i R)
    (child : ∀ x y, S.child y (i,x) ↔ LateChild H i R x y) :
    ∃ B, M.Generation i B ∧ C.Binary B :=
  ⟨_,generation D st h r c child,binary D h r⟩

#print axioms certificate
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
