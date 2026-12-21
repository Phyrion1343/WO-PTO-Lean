import OneYTruth.WeakTR.PortWeightCarry

/-! Strict decrease for an actual deletion, δ or sibling split at a direct g. The mark of the f is irrelevant. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}

variable (src : Frame d p₀ f l₀) (mrk : MarkedBy d l₀ T)
    (tgt : Frame e p₁ f' l₁) (mrk' : MarkedBy e l₁ T) (bk : Bank op T (zero A) cap)
include src mrk tgt mrk' bk
omit mrk mrk' bk in
theorem same_label_before (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ x)
    (n : mem i x) (ne : ¬lookup p₀ x i) : lookup l₀ i z ↔ lookup l₁ i z := by
  rcases rw₀ with ⟨_,_,rfl,_,_,t⟩|⟨_,_,_,_,_,_,_,sm,_,lab⟩
  · exact (t.keep src n ne).symm
  obtain ⟨_,_,q⟩ := src.mark (sm.ord.1 _ sm.first _ n)
  have v := lab.at_tile s sm (sm.original s (sm.ord.1 _ sm.first _ n)) src.data.single q
  have r := (v.resolve_right (by rintro ⟨rfl,_⟩; exact SetTree.irrefl _ n)).2
  exact ⟨fun a => src.data.single q a ▸ r,fun a => tgt.data.single r a ▸ q⟩

variable (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ x)
include rw₀

omit mrk mrk' bk in
theorem g_before (ed : lookup p₀ x i) (m : mem j x) :
    DirectG d p₀ l₀ i j z ↔ DirectG e p₁ l₁ i j z := by
  have pr := rw₀.prefix s src (j:=i) m
  have eq (v : lookup p₀ j i) : lookup l₀ j (pair (chipG A) z) ↔
      lookup l₁ j (pair (chipG A) z) :=
    same_label_before s src tgt rw₀ m (by
      intro q
      obtain rfl := src.tree.single ed q
      exact SetTree.irrefl _ (src.tree.back (src.tree.ord.1 _ rw₀.cut _ m) v))
  exact ⟨fun a => ⟨(rw₀.limit s).down tgt.tree.ord m,pr.mp a.2.1,(eq a.2.1).mp a.2.2⟩,
    fun a => ⟨src.tree.ord.1 _ rw₀.cut _ m,pr.mpr a.2.1,(eq (pr.mpr a.2.1)).mpr a.2.2⟩⟩

theorem fee_rewrite (ed : lookup p₀ x i) (g₀ : Kind l₀ x (chipG A))
    (p : Fee op d p₀ l₀ i v) (q : Fee op e p₁ l₁ i w) : mem w v := by
  obtain ⟨d',ts⟩ := direct_terms s src mrk (.inr rfl) i
  obtain ⟨e',us⟩ := direct_terms s tgt mrk' (.inr rfl) i
  have n := src.tree.back rw₀.cut ed
  have eq := fun {j z} (m : mem j x) => g_before s (z:=z) src tgt rw₀ ed m
  let E (j u : Obj A) := mem j d' ∧ mem j x ∧ j = u
  have pr : Pairs E (DirectG d p₀ l₀ i) (DirectG e p₁ l₁ i) d' e' := by
    refine ⟨fun a b => Defined.arithmetic s ((a.mem (.const _ d')).and
      ((a.mem (.const _ x)).and (a.eq b))),?_,?_,?_⟩
    · rintro j u ⟨a,b,rfl⟩
      obtain ⟨_,r⟩ := (ts.exactDom _).mp a
      exact ⟨a,(us.exactDom _).mpr ⟨_,(eq b).mp r⟩⟩
    · rintro i j u v ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
      rfl
    rintro i j m ⟨_,h,rfl⟩
    exact eq h
  obtain ⟨m,l⟩ := g₀
  have ox := member_ord src.tree.ord rw₀.cut
  refine pr.drop_weight s ts bk us ⟨rw₀.cut,ed,l⟩ ?_ ?_ p q
  · intro j h ne
    obtain ⟨_,r⟩ := (ts.exactDom _).mp h
    refine ⟨_,h,?_,rfl⟩
    rcases SetTree.Build.compare _ _ (member_ord src.tree.ord r.1) ox with a|a|a
    · exact a
    · exact (ne a).elim
    rcases rw₀ with ⟨tip,_⟩|⟨_,_,_,_,_,ex,_⟩
    · exact (opposite ox (tip.2 _ r.1) a).elim
    obtain ⟨_,u,b⟩ := ex.child s src r.1 a
    obtain rfl := src.tree.single r.2.1 u
    exact (opposite (member_ord ox n) b n).elim
  intro j z r ne
  by_cases h : mem j x
  · exact ⟨_,⟨(ts.exactDom _).mpr ⟨_,(eq h).mpr r⟩,h,rfl⟩,h⟩
  have lim : Le x j := by
    rcases SetTree.Build.compare _ _ ox (member_ord tgt.tree.ord r.1) with t|t|t
    · exact .inl t
    · exact .inr t
    exact (h t).elim
  obtain ⟨_,_,_,_,_,_,_,mark,sm,_,lab,img⟩ := rw₀.later s src n r.1 lim r.2.1
  obtain rfl := MarkAt.unique src.data.single (show MarkAt l₀ x m from ⟨_,l⟩) mark
  obtain ⟨_,_,u,t⟩ := (lab.at_tile s sm img src.data.single l).resolve_left (fun q => q.1 rfl)
  obtain ⟨_,rfl⟩ := pair_split (tgt.data.single r.2.2 t)
  exact (ne u).elim

#print axioms fee_rewrite

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
