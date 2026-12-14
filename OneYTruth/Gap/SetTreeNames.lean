import OneYTruth.Gap.SetTreeSymbols

/-! Extensional quotient of a readable comparison table.

Packed symbols occupy part of the head. Malformed arguments decode
to a fixed symbol, so the coding is total on all old objects.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open Reduct Function NameCode BoundedDef HullTriangle
attribute [local instance] indexOrder
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {π : Y → X}
    {s t : X → Symbol H k} {T : Names.Table (Index H k) (Symbol H k)}

namespace Decode
variable (d : Symbol H k)

open scoped Classical in
noncomputable def read (w : Old V) : Symbol H k :=
  if h : ∃ y : Symbol H k, NameCode.pack H y = w then h.choose else d

theorem exact (x : Symbol H k) : read d (NameCode.pack H x) = x := by
  unfold read
  rw [dif_pos (show ∃ y, NameCode.pack H y = NameCode.pack H x from ⟨x,rfl⟩)]
  exact NameCode.pack_inj H k (show ∃ y, NameCode.pack H y = NameCode.pack H x from ⟨x,rfl⟩).choose_spec

theorem iff (w : Old V) (x : Symbol H k) :
    read d w = x ↔ NameCode.pack H x = w ∨
      (¬∃ y : Symbol H k, NameCode.pack H y = w) ∧ d = x := by
  by_cases h : ∃ y : Symbol H k, NameCode.pack H y = w
  · obtain ⟨y,rfl⟩ := h
    rw [exact]
    exact ⟨fun e => .inl (congrArg _ e.symm),
      fun q => (NameCode.pack_inj H k (q.resolve_right fun n => n.1 ⟨y,rfl⟩)).symm⟩
  have l : NameCode.pack H x ≠ w := fun a => h ⟨x,a⟩
  simp [read,h,l]

theorem test {w : X → Old V} (a : Term Γ (fun i => (w i).val)) (t : Seen H Γ s) :
    Def V Γ (fun i => read d (w i) = s i) := by
  have e : Def V Γ (fun i => ∃ y : Symbol H k, NameCode.pack H y = w i) :=
    seenEx fun _ m _ v => v.encode (m.term a)
  exact ((t.encode a).or (e.neg.and ((Seen.const d).equal t))).congr fun _ => (iff d _ _).symm

theorem bind {w : X → Old V} (a : Term Γ (fun i => (w i).val)) {R : X → Symbol H k → Prop}
    (f : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Symbol H k, Seen H Δ y → Def V Δ (fun u => R (π u) (y u))) :
    Def V Γ (fun i => R i (read d (w i))) := by
  have e : Def V Γ (fun i => ∃ y, read d (w i) = y ∧ R i y) :=
    seenEx fun π m y t => (test d (m.term a) t).and (f π m y t)
  exact e.congr fun _ => by simp

theorem two {r : Symbol H k → Symbol H k → Prop} (u : SymbolRead H r)
    {x y : X → Old V} (a : Term Γ (fun i => (x i).val)) (b : Term Γ (fun i => (y i).val)) :
    Def V Γ (fun i => r (read d (x i)) (read d (y i))) := by
  refine bind d a (R := fun i s => r s (read d (y i))) ?_
  intro Y Δ π m s v
  refine bind d (w := y ∘ π) (m.term b) (R := fun i t => r (s i) t) ?_
  intro Z Θ ρ n t w
  exact (v.comp n).test w u

end Decode

theorem fromTable (T : Names.Table (Index H k) (Symbol H k))
    (stage : T.stage = Prod.fst) (same : SymbolRead H T.same) (child : SymbolRead H T.child) :
    ∃ (S : Names.System (Index H k) (Symbol H k)) (P : ℕ → S.Obj → S.Obj → Prop)
      (C : Coding H P), S.toTable = T ∧ Mem P = S.mem ∧ NameRead S C := by
  let S : Names.System (Index H k) (Symbol H k) := ⟨T,firstTable stage same⟩
  let P := fun (_ : ℕ) => S.mem
  let d : Symbol H k := (gate H k (BareNumbers.numbers H).zero,NatPlus.wObj H)
  let C : Coding H P := {
    read := S.name ∘ Decode.read d
    full := by
      intro z
      obtain ⟨x,rfl⟩ := S.onto z
      exact ⟨NameCode.pack H x,by rw [comp_apply,Decode.exact]⟩
    eq := fun _ _ a b => (Decode.two d same a b).congr fun _ => (S.eq_name _ _).symm
    mem := fun _ _ a b => Decode.two d (memberTable same child) a b }
  refine ⟨S,P,C,rfl,rfl,?_⟩
  intro X Γ x l r
  have v : Seen H Γ x := ⟨l,r⟩
  let e := fun i : Old V => i.val
  refine Decode.bind d (w := Prod.snd) (Term.snd Γ e)
    (R := fun z u => S.name (x z.1) = S.name u) ?_
  intro Y Δ π m s w
  exact (((v.comp (Map.fst Γ e)).comp m).test w same).congr fun _ => (S.eq_name _ _).symm

#print axioms fromTable

end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
