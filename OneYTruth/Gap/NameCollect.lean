import OneYTruth.Gap.NameRank

/-!
# Adjoining one row to a partial collapse

The image of the predecessors is formed inside the next level
by a bounded formula with the old graph as parameter. No selection
function for the possibly nonstandard set of predecessors is used.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct Levels.History OneY.PairPTO.ACA.Second Formula Function Parse SetRank
variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {ζ : ℕ → U → Prop} {σ : ℕ → U} {w r g x y f p t : U}

namespace Scan
def imageCode : Formula := bounded 1 6 (.and (Graph.entry 7 1 8) (Graph.entry 9 1 0))

theorem imageSmall : Matrix false imageCode :=
  .bd _ _ (by decide) (.both (Val.entry_matrix _ _ _) (Val.entry_matrix _ _ _))

theorem imageReal : imageCode.Real V D σ ζ ↔
    ∃ u, Mem V u (σ 6) ∧ Graph.Entry V (σ 7) u (σ 8) ∧ Graph.Entry V (σ 9) u (σ 0) := by
  simp (disch := decide) only [imageCode,bounded,bel,Mem,Real,Graph.entry_real,
    update_self,update_of_ne]

theorem add_entry (q : Add V g f p) (u : Graph.Pair V p x y) (a b : U) :
    Graph.Entry V f a b ↔ Graph.Entry V g a b ∨ (a = x ∧ b = y) := by
  constructor
  · rintro ⟨z,m,h⟩
    rcases (q _).mp m with s|rfl
    · exact .inl ⟨_,s,h⟩
    exact .inr (h.injective u)
  rintro (⟨z,m,h⟩|⟨rfl,rfl⟩)
  · exact ⟨_,(q _).mpr (.inl m),h⟩
  exact ⟨_,(q _).mpr (.inr rfl),u⟩

theorem extend (H : HeadData V) (h : SetRank.Good V w r g)
    (m : Mem V x w) (d : Eqn V w r g x y) (q : Add V g f p) (u : Graph.Pair V p x y) :
    SetRank.Good V w r f ∧ Graph.Entry V f x y := by
  have agree (a b : U) (z : ∃ v, Graph.Entry V g a v) :
      Graph.Entry V g a b ↔ Graph.Entry V f a b := by
    rw [add_entry q u]
    constructor
    · exact .inl
    rintro (s|⟨rfl,rfl⟩)
    · exact s
    obtain ⟨v,e⟩ := z
    have l : v = b := Canonical.ext H _ _ fun i => ((h _ _ e).2.2 i).trans (d.2 i).symm
    exact l ▸ e
  refine ⟨?_,(add_entry q u _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro a b s
  have t : Mem V a w ∧ Eqn V w r g a b := by
    rcases (add_entry q u _ _).mp s with l|⟨rfl,rfl⟩
    · exact h _ _ l
    exact ⟨m,d⟩
  refine ⟨t.1,fun i k l => ?_,fun i => ?_⟩
  · obtain ⟨v,e⟩ := t.2.1 _ k l
    exact ⟨_,(add_entry q u _ _).mpr (.inl e)⟩
  rw [t.2.2]
  constructor
  · rintro ⟨j,c,b,h⟩
    exact ⟨_,c,b,(add_entry q u _ _).mpr (.inl h)⟩
  rintro ⟨j,c,b,h⟩
  exact ⟨_,c,b,(agree _ _ (t.2.1 _ c b)).mpr h⟩

end Scan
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


open OneY.PairPTO.ACA.Second Formula Function Parse
theorem image {i : Index H k} {w r x g : S.Obj} (u : Mem P M.head.omega (M.level i))
    (mw : Mem P w (M.level i)) (mr : Mem P r (M.level i))
    (mx : Mem P x (M.level i)) (mg : Mem P g (M.level i)) :
    ∃ y, Mem P y (M.level (advance H i)) ∧
      ∀ z, Mem P z y ↔ ∃ v, Mem P v w ∧ Graph.Entry P r v x ∧ Graph.Entry P g v z := by
  let p := M.level i
  let env := update (update (update (fun _ : ℕ => (⟨w,mw⟩ : Inside P p))
    7 ⟨r,mr⟩) 8 ⟨x,mx⟩) 9 ⟨g,mg⟩
  let B := Inside.passage M.head (M.tower.step _).tr u
  obtain ⟨y,t,h⟩ := Presented.restricted M.rows (advance_gt H i) {x | Mem P x p}
    (Set.ext (M.level_show i)) Scan.imageSmall env
  refine ⟨y,(M.level_show _ _).mpr t,fun z => ?_⟩
  rw [h]
  constructor
  · rintro ⟨j,rfl,c⟩
    obtain ⟨v,a,b,d⟩ := Scan.imageReal.mp c
    exact ⟨_,(B.mem v ⟨w,mw⟩).mp a,(B.entry ⟨r,mr⟩ v ⟨x,mx⟩).mp b,
      (B.entry ⟨g,mg⟩ v j).mp d⟩
  rintro ⟨v,a,b,d⟩
  obtain ⟨⟨v,rfl⟩,⟨z,rfl⟩⟩ := B.entry_coords (f := ⟨g,mg⟩) d
  exact ⟨z,rfl,Scan.imageReal.mpr ⟨v,(B.mem v ⟨w,mw⟩).mpr a,(B.entry ⟨r,mr⟩ v ⟨x,mx⟩).mpr b,
    (B.entry ⟨g,mg⟩ v z).mpr d⟩⟩

#print axioms Scan.extend
#print axioms image
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
