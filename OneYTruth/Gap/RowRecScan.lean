import OneYTruth.Gap.RowRecFormula

/-!
# Scanning all candidate prefixes at a stage

A single formula takes the search pool and the closing stage as
parameters. It reevaluates every earlier clause, using only prefixes
which themselves passed the complete recurrence test.
-/
namespace OmegaY.PTO.Gap.Thin.RowRec
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

def scan (A : Raw (Tests V)) (u : U) : State H k r :=
  fun s x => ∃ g, Mem V g u ∧ Valid A (read A g) s ∧ read A g s x

def Write (A : Raw (Tests V)) (t : Index H k r) (u z : U) :=
  ∃ s, s ≤ t ∧ ∃ x, Code A z s x ∧ clause A (scan A u) s x

variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)

include P D

theorem scan_small {u : X → U} (t : Term Γ u) :
    Knows H Γ (fun w => scan A (u w) (k := k) (r := r)) := by
  intro Y Δ π m s x b e
  have l := Map.fst Δ (id : U → U)
  have d : Knows H (up Δ id) (fun w => read A (k := k) (r := r) w.2) :=
    read_small A (Term.snd _ _)
  exact PacketTower.exists_mem (m.term t)
    ((valid_small P D (W := fun w : Y × U => read A w.2) @d (b.comp l)).and (d _ (Map.refl _) (b.comp l) (l.point e)))

theorem write_small {u z : X → U} {s : X → Index H k r} (b : Var H Γ s)
    (t : Term Γ u) (a : Term Γ z) :
    Def V Γ (fun w => Write A (s w) (u w) (z w)) := by
  refine exIndex ?_
  intro Y Δ π m y e
  refine (e.le (b.comp m)).and (exAxis ?_)
  intro Z Λ ρ n x l
  let v := m.trans n
  exact (code_small A (v.term a) (e.comp n) l).and
    (clause_small P D (scan_small P D (v.term t)) (e.comp n) l)

def ctx (H : HeadData V) (A : Raw (Tests V)) (k r : ℕ) :
    Set ((Index H k r × U) × U → U) :=
  {Prod.snd,fun x => x.1.2,fun x => x.1.1.target.val,fun x => num A x.1.1.band.val} ∪
    Set.range (fun i x => (x.1.1.digits i).val)

omit P D in
theorem available {u a : U} {t : Index H k r} (tr : Head.Trans V a)
    (height : Mem V H.height a) (omega : Mem V H.omega a) (l : Mem V u a) :
    Available V (ctx H A k r) (t,u) a := by
  have axis (x : Axis H) : Mem V x.val a :=
    x.prop.elim (tr _ height _) (fun e => e.symm ▸ height)
  rintro _ ((rfl|rfl|rfl|rfl)|⟨i,rfl⟩)
  · exact .inl fun _ => rfl
  · exact .inr ⟨_,l,fun _ => rfl⟩
  · exact .inr ⟨_,axis t.target,fun _ => rfl⟩
  · exact .inr ⟨_,tr _ omega _ ((H.numbers _).mp (Sentence.num A t.band.val).property),fun _ => rfl⟩
  exact .inr ⟨_,axis (t.digits i),fun _ => rfl⟩

include h

theorem write_params (k r : ℕ) :
    ∃ B : Finset U, ∀ (s : Index H k r) (u a b d t : U), Head.Trans V a →
      (∀ z ∈ B, Mem V z a) → Mem V H.height a → Mem V H.omega a → Mem V u a →
      Truth.RowTest V a d t → Levels.Def V (Truth.tests V) b a d t →
      ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔ Mem V z a ∧ Write A s u z := by
  letI := numOrder H
  let Θ := ctx H A k r
  have c : Var H Θ (fun x => x.1.1) := by
    refine ⟨Eval.axis (.inl (.inl (.inr (.inr (.inl rfl))))),?_,
      fun i => Eval.axis (.inl (.inr ⟨i,rfl⟩))⟩
    intro j
    have l : Term Θ (fun x => num A x.1.1.band.val) :=
      .inl (.inl (.inr (.inr (.inr rfl))))
    exact (Def.eq l (Term.const (num A j.val))).congr fun _ =>
      ⟨fun e => Fin.ext (h.numerals.injective (Subtype.ext e)),fun e =>
        congrArg (fun i : Fin r => num A i.val) e⟩
  have t : Term Θ (fun x => x.1.2) := .inl (.inl (.inr (.inl rfl)))
  have z : Term Θ Prod.snd := .inl (.inl (.inl rfl))
  obtain ⟨B,v⟩ := placement H (write_small P D c t z)
  exact ⟨B,fun s u _ _ _ _ tr p a b l => v (s,u) _ _ _ _ tr p (available tr a b l)⟩

omit P D in
theorem write_iff {s t : Index H k r} (e : s ≤ t) {a g u : U}
    (q : ∀ z, Mem V z g ↔ Mem V z a ∧ Write A t u z)
    (C : Levels.History.Closed V u) (up : ∀ z, Mem V z u → Mem V z a)
    (tr : Head.Trans V u)
    (w : Mem V H.omega u) (height : Mem V H.height u) (x : Axis H) :
    read A g s x ↔ clause A (scan A u) s x := by
  constructor
  · rintro ⟨z,m,p⟩
    obtain ⟨_,v,_,y,c,d⟩ := (q z).mp m
    obtain ⟨rfl,rfl⟩ := p.unique h c
    exact d
  intro a₀
  obtain ⟨z,m,p⟩ := code_exists u C tr w height A s x
  exact ⟨z,(q z).mpr ⟨up _ m,s,e,x,p,a₀⟩,p⟩

#print axioms write_params
#print axioms write_iff
end OmegaY.PTO.Gap.Thin.RowRec
