import OneYTruth.Gap.NameCollapse

/-! # Forming sets of ordered pairs by bounded separation -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {a b c d e f g i j l o p r s t v w x y z : U} {mul : Bool}


theorem union (H : HeadData V) (a b : U) :
    ∃ c, ∀ x, Mem V x c ↔ Mem V x a ∨ Mem V x b := by
  obtain ⟨d,h⟩ := double_exists H a b
  obtain ⟨c,k⟩ := PacketTower.unionSet H d
  refine ⟨c,fun x => (k x).trans ?_⟩
  constructor
  · rintro ⟨u,m,l⟩
    rcases (h _).mp m with rfl|rfl
    · exact .inl l
    exact .inr l
  rintro (l|l)
  · exact ⟨a,(h _).mpr (.inl rfl),l⟩
  exact ⟨b,(h _).mpr (.inr rfl),l⟩

def Draws (V : ℕ → U → U → Prop) (g : U) (R : U → U → Prop) : Prop :=
  ∀ z, Mem V z g ↔ ∃ x y, Graph.Pair V z x y ∧ R x y

theorem Draws.entry {R : U → U → Prop} (H : HeadData V) (e : Draws V g R) (x y : U) :
    Graph.Entry V g x y ↔ R x y := by
  constructor
  · rintro ⟨z,m,q⟩
    obtain ⟨_,_,h,t⟩ := (e _).mp m
    obtain ⟨rfl,rfl⟩ := q.injective h
    exact t
  intro h
  obtain ⟨z,t⟩ := pair_exists H x y
  exact ⟨z,(e _).mpr ⟨x,y,t,h⟩,t⟩

theorem Draws.onDomain {R : U → U → Prop} (H : HeadData V) (e : Draws V g R)
    (l : ∀ x y, R x y → Mem V x a)
    (d : ∀ x, Mem V x a → ∃ y, R x y ∧ ∀ z, R x z → z = y) : Graph.OnDomain V g a := by
  constructor
  · intro z m
    obtain ⟨x,y,h,t⟩ := (e _).mp m
    exact ⟨x,y,l _ _ t,h⟩
  intro x m
  obtain ⟨y,h,t⟩ := d _ m
  exact ⟨y,(e.entry H _ _).mpr h,fun z u => t z ((e.entry H _ _).mp u)⟩

def Small₂ (V : ℕ → U → U → Prop) (R : U → U → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} {f g : X → U}, Term Γ f → Term Γ g →
    Def V Γ (fun t => R (f t) (g t))

theorem pairBefore {f g : X → U} (t : Term Γ f) (u : Term Γ g) :
    Def V Γ (fun z => PairLex.Lt V (f z) (g z)) := by
  have coord (a i j : U) (h : Graph.Pair V a i j) : ∃ v, Mem V v a ∧ Mem V i v ∧ Mem V j v := by
    obtain ⟨_,d,_,q,r⟩ := h
    exact ⟨d,(r _).mpr (.inr rfl),(q _).mpr (.inl rfl),(q _).mpr (.inr rfl)⟩
  let a := Term.snd Γ (id : U → U)
  let b := Term.snd (up Γ (id : U → U)) (id : U → U)
  let c := Term.snd (up (up Γ (id : U → U)) id) (id : U → U)
  let d := Term.snd (up (up (up Γ (id : U → U)) id) id) (id : U → U)
  let i := Term.snd (up (up (up (up Γ (id : U → U)) id) id) id) (id : U → U)
  let j := Term.snd (up (up (up (up (up Γ (id : U → U)) id) id) id) id) (id : U → U)
  have k := PacketTower.exists_mem t (PacketTower.exists_mem a
    (PacketTower.exists_mem (a.fst id) (PacketTower.exists_mem (((u.fst id).fst id).fst id)
      (PacketTower.exists_mem d (PacketTower.exists_mem (d.fst id)
      (((PacketTower.pair (V := V) (((t.fst id).fst id).fst id) (b.fst id) c).fst id |>.fst id |>.fst id).and
       ((PacketTower.pair ((((((u.fst id).fst id).fst id).fst id).fst id).fst id) (i.fst id) j).and
        ((Def.mem ((((b.fst id).fst id).fst id).fst id) (i.fst id)).or
          ((Def.eq ((((b.fst id).fst id).fst id).fst id) (i.fst id)).and
           (Def.mem (((c.fst id).fst id).fst id) j))))))))))
  apply k.congr
  intro z
  constructor
  · rintro ⟨_,_,i,_,j,_,_,_,l,_,m,_,p⟩
    exact ⟨i,j,l,m,p⟩
  rintro ⟨i,j,l,m,p,q,r⟩
  obtain ⟨v,mv,mi,mj⟩ := coord _ _ _ p
  obtain ⟨w,mw,ml,mm⟩ := coord _ _ _ q
  exact ⟨v,mv,i,mi,j,mj,w,mw,l,ml,m,mm,p,q,r⟩

end OmegaY.PTO.Gap.Thin.HeadClock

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

include M

theorem plot {a b : S.Obj} {R : S.Obj → S.Obj → Prop} (d : Small₂ P R)
    (bnd : ∀ x y, R x y → Mem P x a ∧ Mem P y b) : ∃ g, Draws P g R := by
  obtain ⟨i,ma,mb,_,c⟩ := M.enlarge a b
  have tr := (M.tower.step i).tr
  let g := fun z => ∃ x, Mem P x a ∧ ∃ y, Mem P y b ∧ Graph.Pair P z x y ∧ R x y
  have h : Def P {id} g := PacketTower.exists_mem (Term.const a) (PacketTower.exists_mem
    (Term.const b) ((PacketTower.pair ((PacketTower.ident.fst id).fst id)
      ((Term.snd _ _).fst id) (Term.snd _ _)).and (d ((Term.snd _ _).fst id) (Term.snd _ _))))
  obtain ⟨f,t⟩ := sliced M.head (M.level i) h
  refine ⟨f,fun z => (t z).trans ?_⟩
  constructor
  · rintro ⟨_,x,_,y,_,l⟩
    exact ⟨x,y,l⟩
  rintro ⟨x,y,l,e⟩
  obtain ⟨u,v⟩ := bnd x y e
  obtain ⟨z',p,q⟩ := c.pair _ _ (tr _ ma _ u) (tr _ mb _ v)
  exact ⟨Val.Bounded.pair_unique M.head q l ▸ p,x,u,y,v,l,e⟩

theorem edges (w : S.Obj) : ∃ r, PairLex.Edges P w r := by
  let R := fun x y => Mem P x w ∧ Mem P y w ∧ PairLex.Lt P x y
  have d : Small₂ P R := fun t u => (Def.mem t (.const _)).and
    ((Def.mem u (.const _)).and (pairBefore t u))
  obtain ⟨r,h⟩ := M.plot (a := w) (b := w) d fun _ _ h => ⟨h.1,h.2.1⟩
  exact ⟨r,h.entry M.head⟩

#print axioms plot
#print axioms edges
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
