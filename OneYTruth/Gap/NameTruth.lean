import OneYTruth.Gap.NameBridge

/-! The lifted satisfaction predicate is independent of representatives.
A counterexample of minimal internal formula depth would yield two
different truth values for the same unfolded clause on objects. -/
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

def Lift (D : Copy C M.head) (i : Index H k)
    (R : Num V → Num V → Old V → Old V → Prop) (x v : S.Obj) :=
  ∃ n f g, send D f = x ∧ Rep D i n g v ∧ Sat H i R n f g

theorem Rep.lift (a : Rep D i n g v) (h : Sat H i R n f g) :
    Lift D i R (send D f) v := ⟨n,f,g,rfl,a,h⟩

theorem Rep.unpack (a : Rep D i n g v) (l : Lift D i R (send D f) v) :
    ∃ q, Rep D i n q v ∧ Sat H i R n f q := by
  obtain ⟨m,u,q,e,p,h⟩ := l
  obtain rfl := send_inj D e
  obtain rfl := a.length p
  exact ⟨q,p,h⟩

variable (D)

theorem binary (h : NameRead S C) (r : SatRead H i R) : C.Binary (Lift D i R) := by
  intro X Γ u v a b
  apply exNumber H
  intro Y Δ π t n l
  apply exOld H
  intro Z Θ ρ e f d
  apply exOld H
  intro W Ω τ q g w
  have m := t.trans (e.trans q)
  have x := q.term (e.term l)
  exact ((D.read (f ∘ τ) (q.term d)).eq (a.comp _ m)).and
    ((rep_def D h i (n:=n ∘ ρ ∘ τ) (g:=g) x w (b.comp _ m)).and
      (r (n ∘ ρ ∘ τ) (f ∘ τ) g x (q.term d) w))

def Disagree (D : Copy C M.head) (i : Index H k)
    (R : Num V → Num V → Old V → Old V → Prop) (d : Num V) :=
  ∃ n f g v, Depth H n f d ∧ Rep D i n g v ∧ Lift D i R (send D f) v ∧ ¬Sat H i R n f g

theorem depth_def {n d : X → Num V} {f : X → Old V}
    (a : Term Γ (fun x => (n x).val)) (c : Term Γ (fun x => (f x).val))
    (b : Term Γ (fun x => (d x).val)) : Def V Γ (fun x => Depth H (n x) (f x) (d x)) := by
  let Y := fun B => OldDef.Number B × OldDef.Obj B × OldDef.Number B
  let Δ := scope (X:=Y) ⟨U,V,H⟩ Γ (fun x => (n x,f x,d x))
  exact applyAt (Form.depth (X:=Y) (Γ:=Δ) (a:=fun _ z => z.1)
    (f:=fun _ z => z.2.1) (d:=fun _ z => z.2.2) a c b)

theorem disagree_def (h : NameRead S C) (r : SatRead H i R) :
    Def V {fun d : Num V => d.val} (Disagree D i R) := by
  apply exNumber H
  intro Y Δ π t n l
  apply exOld H
  intro Z Θ ρ e f c
  apply exOld H
  intro W Ω τ q g w
  apply exValue (C:=C)
  intro A Λ σ m v b
  have x := m.term (q.term (e.term l))
  have z := m.term (q.term c)
  apply Def.and (depth_def (n:=n ∘ ρ ∘ τ ∘ σ) (f:=f ∘ τ ∘ σ) (d:=π ∘ ρ ∘ τ ∘ σ)
    x z ((t.trans (e.trans (q.trans m))) _ (Set.mem_singleton _)))
  apply Def.and (rep_def D h i (n:=n ∘ ρ ∘ τ ∘ σ) (g:=g ∘ σ) x (m.term w) b)
  exact (binary D h r (D.read (f ∘ τ ∘ σ) z) b).and
    (r (n ∘ ρ ∘ τ ∘ σ) (f ∘ τ ∘ σ) (g ∘ σ) x z (m.term w)).neg

theorem consistent (h : NameRead S C) (r : SatRead H i R)
    (st : S.stage = Prod.fst) (c : Realizes S i R) (d : Num V) : ¬Disagree D i R d := by
  intro no
  obtain ⟨d,⟨n,f,g,v,depth,a,l,neg⟩,min⟩ :=
    choose_min H (BoundedDef.numbers H) (disagree_def D h r) ⟨d,no⟩
  have ih (m p q w) (ch : Child (part V) f p) (rep : Rep D i m q w) :
      Sat H i R m p q ↔ Lift D i R (send D p) w := by
    refine ⟨rep.lift,fun t => ?_⟩
    obtain ⟨z,_,u⟩ := rep.unpack t
    obtain ⟨e,b⟩ := depth_exists H (Computes.admits c u).1
    exact Classical.byContradiction fun fail =>
      min e (depth.earlier ch b) ⟨_,_,_,_,b,rep,t,fail⟩
  obtain ⟨q,b,p⟩ := a.unpack l
  apply neg
  apply (Computes.eval c depth.1 a.low).mpr
  exact (a.bridge st ih).mpr ((b.bridge st ih).mp ((Computes.eval c depth.1 b.low).mp p))

variable {D}

theorem Rep.truth (a : Rep D i n g v) (h : NameRead S C) (r : SatRead H i R)
    (st : S.stage = Prod.fst) (c : Realizes S i R) :
    Sat H i R n f g ↔ Lift D i R (send D f) v := by
  refine ⟨a.lift,fun l => ?_⟩
  obtain ⟨q,_,u⟩ := a.unpack l
  obtain ⟨d,t⟩ := depth_exists H (Computes.admits c u).1
  exact Classical.byContradiction fun no =>
    consistent D h r st c d ⟨_,_,_,_,t,a,l,no⟩

theorem Rep.select (a : Rep D i n g v) (h : NameRead S C) (r : SatRead H i R)
    (st : S.stage = Prod.fst) (c : Realizes S i R) (l : s.1 < i) :
    Select P (Lift D i R) (send D f) v (S.name s) ↔
      ∃ q, Push H g n s q ∧ Sat H i R (bump H n) f q := by
  obtain ⟨q,w,q',e,b⟩ := a.append st l
  constructor
  · rintro ⟨y,t,m⟩
    obtain rfl := e.unique M.head t
    exact ⟨_,q',(b.truth h r st c).mpr m⟩
  rintro ⟨z,t,m⟩
  obtain rfl := q'.unique t
  exact ⟨_,e,b.lift m⟩

theorem correct (D : Copy C M.head) (h : NameRead S C) (r : SatRead H i R)
    (st : S.stage = Prod.fst) (c : Realizes S i R) :
    Correct P (M.level i) (Lift D i R) := by
  intro x v z w l u
  obtain ⟨m,a,d,images⟩ := u
  obtain rfl := Val.same_length M.head l d
  obtain ⟨n,rfl⟩ := slot_of_finite D a
  obtain ⟨f,rfl,t⟩ := code_of_well D w
  obtain ⟨g,b⟩ := from_value D h st ⟨_,a,l,images⟩ l
  refine (b.truth h r st c).symm.trans ((Computes.eval c t b.low).trans ?_)
  exact b.bridge st (fun _ _ _ _ _ y => y.truth h r st c)

#print axioms binary
#print axioms correct
#print axioms Rep.select
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
