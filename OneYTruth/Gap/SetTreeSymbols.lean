import OneYTruth.Gap.NameLate
import OneYTruth.Gap.NameListAmbient
import OneYTruth.Gap.HullTriangle

/-! Reading the comparison table on an arbitrary internally bounded
tuple of symbols. In particular, agreement is an equivalence relation
by definable least failure, without external induction on addresses. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open Reduct Function NameCode BoundedDef HullTriangle
attribute [local instance] indexOrder
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {π : Y → X}
    {s t : X → Symbol H k} {T : Names.Table (Index H k) (Symbol H k)}

def SymbolRead (H : HeadData V) (r : Symbol H k → Symbol H k → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} (s t : X → Symbol H k),
    Input H Γ (fun x => (s x).1) → Term Γ (fun x => (s x).2.val) →
    Input H Γ (fun x => (t x).1) → Term Γ (fun x => (t x).2.val) →
      Def V Γ (fun x => r (s x) (t x))

structure Seen (H : HeadData V) (Γ : Set (X → U)) (s : X → Symbol H k) : Prop where
  time : Input H Γ (fun x => (s x).1)
  data : Term Γ (fun x => (s x).2.val)

theorem Seen.comp (a : Seen H Γ s) (m : Map Δ Γ π) : Seen H Δ (s ∘ π) :=
  ⟨a.time.comp _ m,m.term a.data⟩

theorem Seen.const (x : Symbol H k) : Seen H Γ (fun _ => x) :=
  ⟨Input.const _,Term.const _⟩

theorem Seen.test {r : Symbol H k → Symbol H k → Prop}
    (a : Seen H Γ s) (b : Seen H Γ t) (h : SymbolRead H r) :
    Def V Γ (fun x => r (s x) (t x)) :=
  h s t a.time a.data b.time b.data

theorem Seen.equal (a : Seen H Γ s) (b : Seen H Γ t) :
    Def V Γ (fun x => s x = t x) :=
  ((index_eq a.time b.time).and (Def.eq a.data b.data)).congr
    fun _ => ⟨fun ⟨l,r⟩ => Prod.ext l (Subtype.ext r),fun e => by rw [e]; exact ⟨rfl,rfl⟩⟩

theorem Seen.encode {x : X → Old V} (a : Seen H Γ s) (b : Term Γ (fun i => (x i).val)) :
    Def V Γ (fun i => NameCode.pack H (s i) = x i) := pack_ambient a.time a.data b

theorem seenEx {P : X → Symbol H k → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ s : Y → Symbol H k, Seen H Δ s → Def V Δ (fun y => P (π y) (s y))) :
    Def V Γ (fun x => ∃ s, P x s) := by
  have q : Def V Γ (fun x => ∃ i u, P x (i,u)) := by
    refine some_index ?_
    intro Y Δ π m i l
    refine exOld H ?_
    intro Z Θ ρ n u t
    exact d _ (Map.trans m n) (fun z => (i (ρ z),u z)) ⟨l.comp ρ n,t⟩
  exact q.congr fun _ => ⟨fun ⟨i,u,e⟩ => ⟨_,e⟩,fun ⟨s,e⟩ => ⟨s.1,s.2,e⟩⟩

theorem seenAll {P : X → Symbol H k → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ s : Y → Symbol H k, Seen H Δ s → Def V Δ (fun y => P (π y) (s y))) :
    Def V Γ (fun x => ∀ s, P x s) :=
  (seenEx (P := fun x s => ¬P x s) fun π m s t => (d π m s t).neg).neg.congr fun _ => by simp

theorem Seen.le {i : X → Index H k} (a : Seen H Γ s) (l : Input H Γ i) :
    Def V Γ (fun x => (s x).1 ≤ i x) :=
  (lt_ambient l a.time).neg.congr fun _ => not_lt

theorem firstTable (stage : T.stage = Prod.fst) (same : SymbolRead H T.same) : T.First := by
  have f : Readable H k T.Laws := by
    intro X Γ i l r
    have w : Input H Γ i := ⟨l,r⟩
    unfold Names.Table.Laws
    rw [stage]
    refine Def.and (seenAll ?_) (Def.and (seenAll ?_) (seenAll ?_))
    · intro Y Δ π m s a
      exact (a.le (w.comp π m)).imp (a.test a same)
    · intro Y Δ π m s a
      refine seenAll ?_
      intro Z Θ ρ n t b
      have e := w.comp _ (m.trans n)
      have d := a.comp n
      exact (d.le e).imp ((b.le e).imp ((d.test b same).imp (b.test d same)))
    intro Y Δ π m s a
    refine seenAll ?_
    intro Z Θ ρ n t b
    refine seenAll ?_
    intro W Λ σ o u c
    have e := w.comp _ ((m.trans n).trans o)
    have d := a.comp (n.trans o)
    have p := b.comp o
    exact (d.le e).imp ((p.le e).imp ((c.le e).imp
      ((d.test p same).imp ((p.test c same).imp (d.test c same)))))
  intro e
  obtain ⟨i,l,v⟩ := least_address (P := fun i => ¬T.Laws i) (fun i u w => (f i u w).neg) e
  exact ⟨i,l,fun j l => not_not.mp (v j l)⟩

theorem memberTable (same : SymbolRead H T.same) (child : SymbolRead H T.child) :
    SymbolRead H T.member := by
  intro X Γ s t l a r b
  have p : Seen H Γ s := ⟨l,a⟩
  have q : Seen H Γ t := ⟨r,b⟩
  refine seenEx ?_
  intro Y Δ π m u w
  exact (w.test (q.comp m) child).and ((p.comp m).test w same)

#print axioms firstTable
#print axioms memberTable

end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
