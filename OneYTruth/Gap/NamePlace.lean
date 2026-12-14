import OneYTruth.Gap.NameGrid

/-!
# Address bounds for arithmetic certificates

If the points admit a readable assignment strictly below an address,
the order type computed by a chart lies below or at that address.
The least-disagreement argument uses the source separation instance.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {Γ : Set (X → U)} {H : HeadData V} {C : Coding H T} {k : ℕ}
  {a b c d e f g i j l o p r s t v w x y z : W} {mul : Bool}


theorem Input.comp {Y : Type} {Δ : Set (Y → U)} {i : X → Index H k}
    (h : Input H Γ i) (f : Y → X) (m : ∀ t ∈ Γ, Term Δ (t ∘ f)) :
    Input H Δ (i ∘ f) := ⟨h.first.comp _ m,fun j => (h.rest j).comp _ m⟩

theorem some_index {R : X → Index H k → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), (∀ t ∈ Γ, Term Δ (t ∘ π)) →
      ∀ u : Y → Index H k, Input H Δ u → Def V Δ (fun y => R (π y) (u y))) :
    Def V Γ (fun x => ∃ i, R x i) := by
  have d : Def V (up Γ BoundedDef.nat) (fun z => ∃ v, R z.1 (toLex (z.2,toLex v))) := by
    refine some_vec ?_
    intro Y Δ π incl v ev
    exact h (Prod.fst ∘ π) (fun t p => ((show Term Γ t from .inl p).fst _).comp π incl)
      (fun y => toLex ((π y).2,toLex (v y))) ⟨(Term.snd Γ _).comp _ incl,ev⟩
  exact (d.ex (BoundedDef.numbers H)).congr fun _ =>
    ⟨fun ⟨a,v,t⟩ => ⟨_,t⟩,fun ⟨i,t⟩ => ⟨(ofLex i).1,ofLex (ofLex i).2,t⟩⟩

theorem index_eq {i j : X → Index H k} (p : Input H Γ i) (q : Input H Γ j) :
    Def V Γ (fun x => i x = j x) := by
  have d := Def.finite (V := V) H.carrier fun a => Def.eq (p.rest a) (q.rest a)
  refine ((Def.eq p.first q.first).and d).congr ?_
  intro x
  constructor
  · exact fun ⟨u,v⟩ => ofLex.injective (Prod.ext (Subtype.ext u)
      (ofLex.injective (funext fun t => obj_inj H (Subtype.ext (v t)))))
  intro h
  simp only [h, and_self, forall_const]

theorem Input.const (i : Index H k) : Input H Γ (fun _ => i) :=
  ⟨Term.const _,fun _ => Term.const _⟩

noncomputable def gate (H : HeadData V) (k : ℕ) (n : Num V) : Index H k :=
  toLex (n,toLex fun _ => zero H)

theorem before_gate (H : HeadData V) {u : Index H k} {n : Num V} :
    u < gate H k n ↔ cast H (ofLex u).1 < cast H n := by
  letI := numOrder H
  constructor
  · intro l
    rcases Prod.Lex.lt_iff.mp l with l|⟨_,i,_,l⟩
    · exact l
    exact ((zero_le H _).not_gt l).elim
  exact fun l => Prod.Lex.lt_iff.mpr (.inl l)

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

variable {a b c d : S.Obj} {mul : Bool}

theorem placed (q : Query S C) (D : Score C k mul a b) (op : Thin.Index.Op P mul a b c) :
    PacketTower.Below P c (M.idx (gate H k D.limit)) := by
  obtain ⟨A⟩ := PacketTower.chart op
  let R := fun x y => ∃ u, M.idx u = y ∧ ∃ i j, Thin.Index.Row P A.graph i j x ∧ D.tag i j u
  have h : C.Binary R := by
    intro X Γ x y l m
    refine some_index (H := H) (k := k) ?_
    intro Y Δ π incl u v
    let old := fun a : Old V => a.val
    let i := (Coding.Computed.new C Δ).fst old
    let j := Coding.Computed.new C (up Δ old)
    refine ((M.ord_query q v).eq (m.comp π incl)).and (Coding.Computed.ex (C := C)
      (P := fun z i => ∃ j, Thin.Index.Row P A.graph i j (x (π z)) ∧ D.tag i j (u z)) ?_)
    exact Coding.Computed.ex (C := C) (P := fun (z : Y × Old V) j =>
      Thin.Index.Row P A.graph (C.read z.2) j (x (π z.1)) ∧ D.tag (C.read z.2) j (u z.1))
      ((Coding.Computed.row _ i j (((l.comp π incl).fst old).fst old)).and
       (D.query i j ((v.fst old).fst old)))
  refine M.same_depth q h A.ord (M.ord_idx _) ?_ ?_
  · intro x m
    obtain ⟨i,j,t⟩ := A.onto x m
    obtain ⟨u,l,e⟩ := D.total _ _ (A.clean.typed t).1
    exact ⟨_,(M.idx_mem _ _).mpr ((before_gate H).mpr l),u,rfl,i,j,t,e⟩
  rintro x y p _ _ _ ⟨u,rfl,i,j,r,s⟩ ⟨v,rfl,t,l,z,w⟩
  exact (M.idx_mem _ _).mpr (D.strict (A.clean.typed r).1 (A.clean.typed z).1
    ((A.cmp _ _ _ r _ _ _ z).2.mp p) s w)

theorem place_op (q : Query S C) (D : Score C k mul a b) (oa : Head.Ord P a) (ob : Head.Ord P b) :
    ∃ c, Thin.Index.Op P mul a b c ∧ PacketTower.Below P c (M.idx (gate H k D.limit)) := by
  obtain ⟨c,op⟩ := M.operation q oa ob D
  exact ⟨c,op,M.placed q D op⟩

theorem gate_bound (q : Query S C) (D : M.FullDigits) {n : Num V}
    (pow : Thin.Index.Power P (k+1) M.head.height b) (op : Thin.Index.Times P b a c)
    (l : Mem P (M.nat n).val a) : Mem P (M.idx (gate H k n)) c := by
  letI := numOrder H
  obtain ⟨D⟩ := M.digits q (fun i => (D _).mpr ⟨i,rfl⟩)
  obtain ⟨F⟩ := D.words pow
  obtain ⟨B⟩ := PacketTower.chart op
  let R := fun (j : Index H k) (z : S.Obj) => ∃ w, F.rank (ofLex (ofLex j).2) w ∧
    Thin.Index.Row P B.graph (M.nat (ofLex j).1).val w z
  refine M.dominates q B.ord R ?_ ?_ ?_
  · intro j h
    have inn : Mem P (M.nat (ofLex j).1).val a := by
      rcases h.lt_or_eq with lt|rfl
      · exact op.2.1.1 _ l _ (M.nat_lt ((before_gate H).mp lt))
      exact l
    obtain ⟨w,mw,p⟩ := F.full (ofLex (ofLex j).2)
    obtain ⟨z,t⟩ := B.total _ _ ⟨inn,mw⟩
    exact ⟨z,(B.clean.typed t).2,w,p,t⟩
  · rintro j t z w a ⟨_,u,p⟩ ⟨_,v,r⟩
    apply (B.cmp _ _ _ p _ _ _ r).2.mpr
    rcases Prod.Lex.lt_iff.mp a with f|⟨e,g⟩
    · exact .inl (M.nat_lt f)
    exact .inr ⟨congrArg (fun n => (M.nat n).val) e,F.strict g u v⟩
  · intro Z Δ j z e t
    let r := Coding.Computed.new C Δ
    exact Coding.Computed.ex (C := C) (P := fun x w =>
        F.rank (ofLex (ofLex (j x)).2) w ∧
          Thin.Index.Row P B.graph (M.nat (ofLex (j x)).1).val w (z x))
      ((F.query _ _ (fun h => (e.rest h).fst _) r).and
        (Coding.Computed.row _ ((M.nat_query q e.first).fst _) r (t.fst _)))

#print axioms place_op
#print axioms gate_bound
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
