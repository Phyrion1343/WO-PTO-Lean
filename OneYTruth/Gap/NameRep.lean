import OneYTruth.Gap.NameLate
import OneYTruth.Gap.HullTriangle

/-! An internal parameter word represents an assignment by giving an
earlier name with the indicated value at every slot. The assignment
and the parameter word may belong to different internal universes. -/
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

def Covers (D : Copy C M.head) (n : Num V) (g : Old V) (v : S.Obj) :=
  ∀ j (s : Symbol H k), cast H j < cast H n → Read H g j s →
    Graph.Entry P v (slot D j) (S.name s)

structure Rep (D : Copy C M.head) (i : Index H k) (n : Num V) (g : Old V) (v : S.Obj) : Prop where
  low : ListOf H i n g
  dom : Graph.OnDomain P v (slot D n)
  cov : Covers D n g v

theorem name_lt (M : Model H k S P) (st : S.stage = Prod.fst) (l : s.1 < i) :
    Mem P (S.name s) (M.level i) :=
  (M.level_show i _).mpr ⟨s,by rw [st]; exact l,rfl⟩

theorem to_name (M : Model H k S P) (st : S.stage = Prod.fst) (l : Mem P z (M.level i)) :
    ∃ s, s.1 < i ∧ S.name s = z := by
  obtain ⟨s,r,rfl⟩ := (M.level_show i _).mp l
  rw [st] at r
  exact ⟨s,r,rfl⟩

namespace Rep

theorem entry (h : Rep D i n g v) (t : Read H g j s) :
    Graph.Entry P v (slot D j) (S.name s) :=
  h.cov _ _ (h.low.index t) t

theorem length (h : Rep D i n g v) (q : Rep D i m f v) : n = m :=
  slot_inj D (Val.same_length M.head h.dom q.dom)

theorem unique (h : Rep D i n g v) (q : Rep D i n g w) : v = w := by
  have sub {v w : S.Obj} (h : Rep D i n g v) (q : Rep D i n g w) (z) (l : Mem P z v) :
      Mem P z w := by
    obtain ⟨a,b,m,p⟩ := h.dom.1 _ l
    obtain ⟨j,rfl,t⟩ := slot_member D m
    obtain ⟨s,_,u⟩ := h.low.low j t
    obtain rfl := h.dom.single ⟨z,l,p⟩ (h.entry u)
    obtain ⟨y,n,r⟩ := q.entry u
    exact (Val.Bounded.pair_unique M.head r p) ▸ n
  exact Check.ext M.head v w fun z => ⟨sub h q z,sub q h z⟩

theorem value (h : Rep D i n g v) (st : S.stage = Prod.fst) :
    Val.FunctionTo P (M.level i) v := by
  refine ⟨_,finite _ _,h.dom,?_⟩
  intro a z e
  obtain ⟨j,rfl,t⟩ := slot_member D (h.dom.domain e)
  obtain ⟨s,l,u⟩ := h.low.low j t
  exact (h.dom.single (h.entry u) e) ▸ name_lt M st l

theorem keeps (h : Rep D i n g v) (st : S.stage = Prod.fst)
    (l : s.1 < i) (r : Push H g n s q) (a : Val.Append P v (S.name s) w) :
    Rep D i (bump H n) q w := by
  have new := Levels.History.append_to M.head (h.value st) (name_lt M st l) a
  obtain ⟨j,_,dom,_⟩ := new
  obtain rfl := Check.ext M.head j (slot D (bump H n)) fun x =>
    (a.length M.head h.dom dom x).trans (slot_next D n x).symm
  refine ⟨r.keeps h.low l,dom,?_⟩
  intro j t _ u
  apply (a.entry M.head h.dom).mpr
  rcases (r.read _ _).mp u with p|⟨rfl,rfl⟩
  · exact .inl (h.entry p)
  exact .inr ⟨rfl,rfl⟩

theorem append (h : Rep D i n g v) (st : S.stage = Prod.fst) (l : s.1 < i) :
    ∃ q w, Push H g n s q ∧ Val.Append P v (S.name s) w ∧ Rep D i (bump H n) q w := by
  obtain ⟨_,_,_,_,b⟩ := M.cover_row i
  obtain ⟨q,r,_⟩ := h.low.append l
  obtain ⟨w,_,a⟩ := b.1.2.2 _ ((b.1.1 _).mpr (h.value st)) _ (name_lt M st l)
  exact ⟨_,_,r,a,h.keeps st l r a⟩

end Rep

theorem exNumber (H : HeadData V) {A : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Num V, Term Δ (fun z => (y z).val) → Def V Δ (fun z => A (π z) (y z))) :
    Def V Γ (fun x => ∃ y, A x y) :=
  (h Prod.fst (Map.fst Γ BoundedDef.nat) Prod.snd (Term.snd _ _)).ex (BoundedDef.numbers H)

theorem allNumber (H : HeadData V) {A : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Num V, Term Δ (fun z => (y z).val) → Def V Δ (fun z => A (π z) (y z))) :
    Def V Γ (fun x => ∀ y, A x y) :=
  (h Prod.fst (Map.fst Γ BoundedDef.nat) Prod.snd (Term.snd _ _)).all (BoundedDef.numbers H)

theorem allNames {A : X → Symbol H k → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ s : Y → Symbol H k, Input H Δ (fun y => (s y).1) → Term Δ (fun y => (s y).2.val) →
      Def V Δ (fun y => A (π y) (s y))) :
    Def V Γ (fun x => ∀ s, A x s) := by
  suffices Def V Γ (fun x => ∃ b a, ¬A x (b,a)) by
    exact this.neg.congr fun _ => by simp
  apply some_index
  intro Y Δ π m b t
  apply exOld H
  intro Z Θ ρ e a l
  exact (h _ (Map.trans m e) (fun z => (b (ρ z),a z)) (t.comp _ e) l).neg

theorem exValue {A : X → S.Obj → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ v : Y → S.Obj, C.Computed Δ v → Def V Δ (fun y => A (π y) (v y))) :
    Def V Γ (fun x => ∃ y, A x y) :=
  Coding.Computed.ex (C:=C) (P:=A)
    (h Prod.fst (Map.fst Γ BoundedDef.old) _ (Coding.Computed.new C _))

variable (D)

theorem covers_def (r : NameRead S C) {n : X → Num V} {g : X → Old V} {v : X → S.Obj}
    (a : Term Γ (fun x => (n x).val)) (b : Term Γ (fun x => (g x).val)) (u : C.Computed Γ v) :
    Def V Γ (fun x => Covers D (n x) (g x) (v x)) := by
  apply allNumber H
  intro Y Δ π m j l
  apply allNames
  intro Z Θ ρ e s y t
  apply Def.imp (Def.mem (e.term l) (e.term (m.term a)))
  apply Def.imp (read_ambient (n:=j ∘ ρ) (g:=g ∘ π ∘ ρ) (a:=fun z => (s z).2)
    y t (e.term l) (e.term (m.term b)))
  exact (u.comp _ (m.trans e)).entry (D.read (pos H ∘ j ∘ ρ) (e.term l)) (r _ y t)

theorem rep_def (r : NameRead S C) (i : Index H k) {n : X → Num V} {g : X → Old V} {v : X → S.Obj}
    (a : Term Γ (fun x => (n x).val)) (b : Term Γ (fun x => (g x).val)) (u : C.Computed Γ v) :
    Def V Γ (fun x => Rep D i (n x) (g x) (v x)) :=
  ((list_ambient (n:=n) (g:=g) (Input.const i) a b).and
    ((u.length (D.read (pos H ∘ n) a)).and (covers_def D r (n:=n) (g:=g) a b u))).congr
      fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.low,h.dom,h.cov⟩⟩

#print axioms rep_def
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
