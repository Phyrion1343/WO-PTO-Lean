import OneYTruth.Gap.NameCollect

/-!
# Set existence for ranked collapses in the name model

Only coordinate-wise bounded separation in the source is used to
locate a least missing value. The source order of addresses need
not admit external well-founded induction.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
variable {U : Type} {V : ℕ → U → U → Prop} {f w : U}

theorem sliced (H : HeadData V) (a : U) {p : U → Prop} (d : Def V {id} p) :
    ∃ b, ∀ z, Mem V z b ↔ Mem V z a ∧ p z := by
  obtain ⟨t,m,e,h,r⟩ := d
  obtain ⟨q,n,j,σ,w,c⟩ := BoundedDef.Def.unary (V := V) m e h a
  obtain ⟨y,k⟩ := Canonical.separate H q n j σ
  rw [w] at k
  exact ⟨y,fun z => (k z).trans (and_congr Iff.rfl ((c z).trans (r z)))⟩

theorem range (H : HeadData V) (s : Graph.Clean V f w) :
    ∃ b, Graph.Onto V f b := by
  obtain ⟨a,m⟩ := PacketTower.parts H f
  have d : Def V {id} (fun y => ∃ x, Mem V x w ∧ Graph.Entry V f x y) :=
    PacketTower.exists_mem (.const w) (P := fun z => Graph.Entry V f z.2 z.1)
      (Def.entry (.const f) (Term.snd _ _) (PacketTower.ident.fst id))
  obtain ⟨b,h⟩ := sliced H a d
  refine ⟨b,fun y => (h y).trans ?_⟩
  constructor
  · exact fun ⟨_,x,_,e⟩ => ⟨_,e⟩
  rintro ⟨x,z,l,p⟩
  obtain ⟨i,_,a,q⟩ := s z l
  exact ⟨(m z l _ _ p).2,x,(p.injective q).1.symm ▸ a,z,l,p⟩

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

variable {w r : S.Obj}
open SetRank

theorem supply (q : Query S C) (R : Rating C k w r)
    {a : Index H k} (mw : Mem P w (M.level a)) (mr : Mem P r (M.level a)) :
    ∀ i x, Mem P x w → R.atIndex x i →
      ∃ y, Scan.Supported P (M.level (finish H (moveUp H a i))) w r x y := by
  let box := fun i => M.level (finish H (moveUp H a i))
  let bad := fun i => ∃ x, Mem P x w ∧ R.atIndex x i ∧
    ¬∃ y, Scan.Supported P (box i) w r x y
  have read : Readable H k bad := by
    intro Y Δ i l d
    have z : Input H Δ i := ⟨l,d⟩
    have b := z.shifts a (f := M.level) (C := C) (fun _ h => M.level_query q h)
    let old := fun t : Old V => t.val
    have n := Coding.Computed.new C Δ
    refine Coding.Computed.ex (C := C) (P := fun t x => Mem P x w ∧ R.atIndex x (i t) ∧
      ¬∃ y, Scan.Supported P (box (i t)) w r x y)
        ((n.mem (.const C w)).and ((R.read _ _ n (z.fst _)).and (Def.neg ?_)))
    exact Coding.Computed.ex (C := C)
      (P := fun (s : Y × Old V) y => Scan.Supported P (box (i s.1)) w r (C.read s.2) y)
      (((b.fst old).fst old).supported w r (n.fst old) (Coding.Computed.new C (up Δ old)))
  intro i x m t
  by_contra l
  obtain ⟨j,⟨x,m,t,n⟩,s⟩ := least_address read ⟨i,x,m,t,l⟩
  let u := moveUp H a j
  have prev := M.tower.nested _ _ (move_above H a j).le
  have om : Mem P M.head.omega (M.level (start H u)) :=
    M.omega ▸ M.number_at (omega_before H u)
  obtain ⟨g,mg,sg⟩ := M.scan om (M.closed (start_open H u)) (prev _ mw) (prev _ mr)
  have complete (z : S.Obj) (v : Mem P z w) (e : Graph.Entry P r z x) :
      ∃ y, Graph.Entry P g z y := by
    obtain ⟨i,_,l⟩ := R.total _ v
    have lt := R.less v m e l t
    obtain ⟨y,f,m,h,d⟩ := not_not.mp (fun b => s _ lt ⟨_,v,l,b⟩)
    exact ⟨y,(sg.graph _ _).mpr ⟨f,M.tower.nested _ _
      (finish_lt_start H (move_strict H a lt)).le _ m,h,d⟩⟩
  have mid := M.tower.nested _ _ (start_lt_table H u).le
  have gmid := M.tower.nested _ _ (table_open H u _ (start_lt_table H u)).le _ mg
  obtain ⟨y,hy,e⟩ := M.image (mid _ om) (mid _ (prev _ mw)) (mid _ (prev _ mr))
    (mid _ (prev _ ((M.tower.step a).tr _ mw _ m))) gmid
  have c := M.closed (finish_open H u)
  have last := M.tower.nested _ _ (table_lt_finish H u).le
  obtain ⟨p,l,pair⟩ := c.pair _ y (last x (mid _ (prev _ ((M.tower.step a).tr _ mw _ m))))
    (M.tower.nested _ _ (finish_open H u _ (table_lt_finish H u)).le _ hy)
  obtain ⟨f,b,add⟩ := c.add _ _ (last _ gmid) l
  exact n ⟨y,f,b,Scan.extend M.head (R.clean M.head sg) m ⟨complete,e⟩ add pair⟩

include M in
theorem ranked (q : Query S C) (R : Rating C k w r) :
    ∃ g b, Graph.OnDomain P g w ∧ Graph.Onto P g b ∧ SetRank.Good P w r g := by
  obtain ⟨a,mw,mr⟩ := M.contain w r
  let j := moveUp H a R.bound
  have before := M.tower.nested _ _ (move_above H a R.bound).le
  have om : Mem P M.head.omega (M.level (start H j)) :=
    M.omega ▸ M.number_at (omega_before H j)
  obtain ⟨g,_,s⟩ := M.scan om (M.closed (start_open H j)) (before _ mw) (before _ mr)
  obtain ⟨b,d⟩ := HeadClock.range M.head s.clean
  have good := R.clean M.head s
  refine ⟨g,b,⟨s.clean,?_⟩,d,good⟩
  intro x m
  obtain ⟨i,lt,h⟩ := R.total _ m
  obtain ⟨y,f,m,h,d⟩ := M.supply q R mw mr i x m h
  exact ⟨y,(s.graph _ _).mpr ⟨f,M.tower.nested _ _
    (finish_lt_start H (move_strict H a lt)).le _ m,h,d⟩,
    fun _ e => R.unique M.head ⟨g,good,e⟩ ⟨f,h,d⟩⟩

#print axioms ranked
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
