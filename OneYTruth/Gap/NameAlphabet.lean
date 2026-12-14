import OneYTruth.Gap.NameFoldPower

/-! # Power alphabets for the open and closed head -/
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

variable {a b : S.Obj}

theorem alphabet (q : Query S C) (D : M.FullDigits)
    (sub : PacketTower.Below P b M.head.height ∨ Check.Succ P M.head.height b) :
    Nonempty (Alphabet C b) := by
  let R := fun x (e : Bool) u => if e then x = M.head.height ∧ u = zero H
    else M.idx (baseDigit H k u) = x
  have cover (x) (m : Mem P x b) : Mem P x M.head.height ∨ x = M.head.height := by
    rcases sub with p|p
    · exact .inl (p x m)
    exact (p _).mp m
  have inside (i) : Mem P (M.idx (baseDigit H k i)) M.head.height := (D _).mpr ⟨i,rfl⟩
  have bad (i) (l : Mem P M.head.height (M.idx (baseDigit H k i))) : False :=
    irreflexive M.head _ (M.head.height_ord.1 _ (inside _) _ l)
  refine ⟨⟨R,?_,?_,?_,?_⟩⟩
  · intro x m
    rcases cover x m with h|rfl
    · obtain ⟨i,rfl⟩ := (D _).mp h
      exact ⟨false,i,rfl⟩
    exact ⟨true,zero H,rfl,rfl⟩
  · intro x y e f u v _ _ l p r
    cases e <;> cases f <;> simp only [R,if_true,Bool.false_eq_true,if_false] at p r
    · subst x y
      exact .inr ⟨rfl,(base_lt H k).lt_iff_lt.mp ((M.idx_mem _ _).mp l)⟩
    · exact .inl ⟨rfl,rfl⟩
    · obtain ⟨rfl,_⟩ := p
      subst y
      exact (bad v l).elim
    · obtain ⟨rfl,_⟩ := p
      obtain ⟨rfl,_⟩ := r
      exact (irreflexive M.head _ l).elim
  · intro x e f u v _ p r
    cases e <;> cases f <;> simp only [R,if_true,Bool.false_eq_true,if_false] at p r
    · exact ⟨rfl,(base_lt H k).injective (M.idx.injective (p.trans r.symm))⟩
    · exact (irreflexive M.head _ ((p.trans r.1) ▸ inside u)).elim
    · exact (irreflexive M.head _ ((r.trans p.1) ▸ inside v)).elim
    exact ⟨rfl,p.2.trans r.2.symm⟩
  intro Z Δ x e u t h
  cases e
  · exact (M.letter q h).eq t
  exact (t.eq (.const C _)).and ((Def.eq h (Term.const (digit H (zero H)))).congr fun _ =>
    ⟨fun d => obj_inj H (Subtype.ext d),fun d => congrArg (digit H) d⟩)

theorem alphabet_power (q : Query S C) (D : M.FullDigits) (o : Head.Ord P b)
    (sub : PacketTower.Below P b M.head.height ∨ Check.Succ P M.head.height b) :
    ∃ c, Thin.Index.Power P (k+1) b c ∧ Head.Ord P c ∧ Nonempty (Fold C (k+1) c) := by
  obtain ⟨A⟩ := M.alphabet q D sub
  exact M.power q o A _ le_rfl

#print axioms alphabet_power
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
