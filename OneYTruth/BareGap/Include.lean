import OneYTruth.BareGap.Outer

/-! The old carrier and its height are preserved. The inclusion is a window for arbitrary internal syntax and certified histories. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open Aux.Tower (Tree)
open scoped Classical
noncomputable section
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : ℕ → W → W → Prop} {C : Coding H P} {Γ : Set (X → U)} {Δ : Set (Y → U)}

variable (G : HeadData P) (C : Coding H P) (h : Induct C)
abbrev rel := relate G C (.inl G.carrier) (.inl G.height)
def inc (C : Coding H P) : W ↪ Space C := ⟨Sum.inl,Sum.inl_injective⟩

theorem down (x : W) (z : Space C) (t : mem z (.inl x)) : ∃ y, inc C y = z := by
  obtain ⟨y,_,rfl⟩ := (pure _ _).mp t
  exact ⟨y,rfl⟩

theorem trans_ground (x : W) :
    Head.Trans (rel G C) (.inl x) ↔ Head.Trans P x := by
  constructor
  · exact fun t y l z m => t (.inl y) l (.inl z) m
  intro t y l z m
  obtain ⟨b,e,rfl⟩ := (pure _ _).mp l
  obtain ⟨c,f,rfl⟩ := (pure _ _).mp m
  exact t b e c f

theorem ord_ground (x : W) :
    Head.Ord (rel G C) (.inl x) ↔ Head.Ord P x := by
  refine and_congr (trans_ground G C x) ⟨fun t y l =>
    (trans_ground G C y).mp (t (.inl y) l),?_⟩
  intro t y l
  obtain ⟨b,e,rfl⟩ := (pure _ _).mp l
  exact (trans_ground G C b).mpr (t b e)


def copy : Old P ≃ Old (rel G C) :=
  Equiv.ofBijective (fun x => ⟨.inl x.val,(G.old _).mp x.property⟩) (by
    constructor
    · intro x y e
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val e))
    rintro ⟨x,h⟩
    obtain ⟨y,b,rfl⟩ := (pure _ _).mp h
    exact ⟨⟨y,(G.old _).mpr b⟩,rfl⟩)

theorem faithful (x y : Old P) :
    Mem (part P) x y ↔ Mem (part (rel G C)) (copy G C x) (copy G C y) := Iff.rfl

def head : HeadData (rel G C) where
  base := basic G C _ _ h
  carrier := .inl G.carrier
  height := .inl G.height
  omega := .inl G.omega
  nameA _ := Iff.rfl
  nameHeight _ := Iff.rfl
  nameOmega _ := Iff.rfl
  old _ := Iff.rfl
  trans := (trans_ground G C _).mpr G.trans
  least := least G C _ _ h
  numbers _ := Iff.rfl
  shared := (G.old _).mp G.shared
  ordinals := by
    intro z
    cases z with
    | inr x => exact ⟨fun l => False.elim l,fun p => p.1⟩
    | inl x =>
      exact (G.ordinals x).trans (and_congr (G.old x) (ord_ground G C x).symm)
  model := iso_head (copy G C) (faithful G C) G.model

def window : Parse.Window P (rel G C) where
  toPassage := Parse.Bound.passage G (head G C h) (inc C) (fun _ _ => Iff.rfl) (down C) rfl
  read := Parse.well_preimage G (head G C h) (inc C) (fun _ _ => Iff.rfl) (down C) rfl
  nums := fun t => down C G.omega _ (t _ (head G C h).least.1)

include h in
theorem lift_runs {i g a : W} (r : Levels.History.Runs P i g a) :
    Levels.History.Runs (rel G C) (.inl i) (.inl g) (.inl a) :=
  ((window G C h).history_absolute (head G C h) _ _ _).mp r

#print axioms head
#print axioms lift_runs
end
end OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
