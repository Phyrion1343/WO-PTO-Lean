import OneYTruth.Gap.EarlyPlacement

/-! The early stages of the certificate construction need no name
generation or separate truth predicate. They are transported directly
from the old histories, including the full nonstandard row tests. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open HullTriangle
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {k : ℕ} {S : Names.System (Index H k) (Symbol H k)}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
namespace EarlyTable
variable (T : EarlyTable H k S) (vl : Constructible Truth.checks (part V))

variable (M : Model H k S P) (F : Copy C M.head)
  (e : ∀ x, (F.e x).val = view vl S x)

include T e in
theorem level_eq (i : O H) :
    M.level (baseDigit H k i) = (F.e (Early H vl i)).val := by
  apply Canonical.ext M.head
  intro z
  rw [M.level_show,e,T.level vl,M.rows.member,T.members vl]

theorem advance_base (H : HeadData V) (k : ℕ) (i : O H) :
    advance H (baseDigit H k i) = baseDigit H k (next H i) := by
  unfold advance baseDigit
  rw [last_set]
  apply ofLex.injective
  refine Prod.ext rfl (ofLex.injective ?_)
  funext j
  by_cases h : j = Fin.last k <;> simp [setLast,h]

include T e in
theorem successor (i : O H) (d t : S.Obj)
    (r : Truth.RowTest P (M.level (baseDigit H k i)) d t) :
    Levels.Def P (Truth.tests P) (M.level (advance H (baseDigit H k i)))
      (M.level (baseDigit H k i)) d t := by
  obtain ⟨v,s,q,h⟩ := early_defines H vl i
  rw [T.level_eq vl M F e] at r
  rw [advance_base,T.level_eq vl M F e,T.level_eq vl M F e]
  obtain ⟨rfl,rfl⟩ := Truth.row_unique M.head r (F.row q)
  exact F.defines h

def LateGeneration (M : Model H k S P) (C : Coding H P) : Prop :=
  ∀ i, Late H i → ∃ R, M.Generation i R ∧ C.Binary R

include T e in
theorem available (q : Model.Query S C) (g : LateGeneration M C) : M.Available := by
  let L : System H M.head k := {
    idx := M.idx
    level := M.level
    below := M.below
    omegaEq := M.omega
    tower := M.tower
    continuous := M.continuous
    ord_at := fun _ _ l => M.number_at l
    level_at := fun _ _ l => M.level_at l
    defn := by
      intro i d t r
      by_cases h : Late H i
      · obtain ⟨R,z,b⟩ := g i h
        exact z.defn (fun _ _ _ _ _ => M.differences q b _ _) r
      obtain ⟨x,rfl⟩ := not_not.mp h
      exact T.successor vl M F e x _ _ r }
  have iff (i : Index H k) : M.Has i ↔ L.Has i := M.available_iff i
  intro i
  by_contra n
  obtain ⟨j,b,h⟩ := M.no_first q ⟨i,n⟩
  exact b ((iff _).mpr (L.step j fun l r => (iff _).mp (h l r)))

include T e in
theorem realize (q : Model.Query S C) (g : LateGeneration M C)
    (ac : Graph.Choice (part V)) (hc : Graph.HC (part V))
    (no : ¬∃ f, Graph.Surj V f H.omega H.height) (L : RankTransfer.Placement H W D) :
    ∃ A : Thin.Model true k P, Nonempty (RankTransfer.Placement A.toHeadData W D) := by
  have u := T.available vl M F e q g
  have old (x) : Mem P (M.idx (baseDigit H k x)) M.head.height :=
    (M.heights_iff q F _).mpr ⟨x,rfl⟩
  obtain ⟨d⟩ := M.digits q old
  have w : (F.e (NatPlus.wObj H)).val = M.head.omega :=
    congrArg (fun x : Old P => x.val) F.omega
  have lay := M.layouts q (M.heights_iff q F)
  exact ⟨⟨M.head,F.ac ac,F.hc hc w,F.vl vl,M.noEnum q d no,
    M.supplied u (F.vl vl) lay,fun _ => M.exhausted q d u (F.vl vl) lay⟩,⟨F.placed L⟩⟩

include T in
theorem present (d : EarlyRead S C) (m : Mem P = S.mem)
    (s : S.Minima) (late : LateDef S) (q : Model.Query S C)
    (g : ∀ {Q : ℕ → S.Obj → S.Obj → Prop} (b : Mem P = Mem Q)
      (M : Model H k S Q) (F : Copy (C.retag b) M.head),
      (∀ x, (F.e x).val = view vl S x) → LateGeneration M (C.retag b))
    (ac : Graph.Choice (part V)) (hc : Graph.HC (part V))
    (no : ¬∃ f, Graph.Surj V f H.omega H.height) (L : RankTransfer.Placement H W D) :
    ∃ (Q : ℕ → S.Obj → S.Obj → Prop) (A : Thin.Model true k Q),
      Nonempty (RankTransfer.Placement A.toHeadData W D) := by
  obtain ⟨Q,b,M,F,t⟩ := T.new_model vl d m s late
  exact ⟨Q,T.realize vl M F t q (g b M F t) ac hc no L⟩

#print axioms successor
#print axioms available
#print axioms present
end EarlyTable
end OmegaY.PTO.Gap.Thin.HeadClock
