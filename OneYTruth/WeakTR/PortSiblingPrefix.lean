import OneYTruth.WeakTR.PortTwinData

/-! Build the copied sibling edges and prove that a strict prefix below the root of a split is literally unchanged. -/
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


variable (src : Frame d p₀ f l₀) (sm : AddressMap x d a b g e h)
include src sm

theorem sibling_edges (cl : SetTree.Closed scene) (nums : mem (omega A) scene) :
    ∃ q, SiblingEdges p₀ g h q := by
  have l := sibling_row s src sm
  have bound : ∀ i j, Sibling p₀ g h i j → mem i e ∧ mem j e := by
    intro i j v
    have y : mem i e := by
      obtain ⟨_,_,_,t,_⟩ := v
      exact (sm.pos.onto _).mpr ⟨_,t⟩
    exact ⟨y,l.inside _ _ y v⟩
  obtain ⟨q,t,_⟩ := encode_tree s (K:=Sibling p₀ g h) l.low bound sm.size cl nums
  exact ⟨_,t⟩

omit src in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Preserved.trans (p : Preserved p₀ f l₀ u p₁ f' l₁)
    (q : Preserved p₁ f' l₁ x p₂ W₀ l₂) (r : Le u x) :
    Preserved p₀ f l₀ u p₂ W₀ l₂ :=
  ⟨fun m => (q.parent (r.down (member_ord sm.ord sm.first) m)).trans (p.parent m),
   fun m => (q.word (r.down (member_ord sm.ord sm.first) m)).trans (p.word m),
   fun m => (q.label (r.down (member_ord sm.ord sm.first) m)).trans (p.label m)⟩

theorem sibling_prefix (edges : SiblingEdges p₀ g h p₁) (wd : SiblingWords f g h e f')
    (lab : SiblingData l₀ g x m e l₁) : Preserved p₀ f l₀ x p₁ f' l₁ := by
  have below {i} (t : mem i x) := sm.ord.1 _ sm.first _ t
  constructor
  · intro i v n
    rw [Encodes.eq edges,sibling_iff s src sm (sm.original s (below n))]
    constructor
    · rintro ⟨_,u,c⟩
      obtain rfl := sm.single _ c (sm.original s (src.tree.inside _ _ (below n) u))
      exact u
    exact fun t => ⟨_,t,sm.original s (src.tree.inside _ _ (below n) t)⟩
  · intro i w n
    obtain ⟨_,t⟩ := src.word (below n)
    obtain ⟨_,_,p⟩ := src.words.2 _ _ t
    obtain ⟨_,b,_,r⟩ := wd.change s src sm (sm.original s (below n)) t p
    have fixed := unchanged_word p (sm.single (zero A)) (by
      intro a b y k
      exact sm.original s (src.tree.ord.1 _ (below n) _
        (src.prior _ _ _ ⟨_,t,_,_,k,(p.limits k).2.1,.inr rfl⟩).2))
    obtain rfl := moved_unique r fixed
    exact ⟨fun k => Exact.single wd (sibling_maps s src sm) b k ▸ t,
      fun k => src.full.single t k ▸ b⟩
  intro i w n
  obtain ⟨_,_,q⟩ := src.mark (below n)
  obtain ⟨_,z⟩ := (lab.at_tile s sm (sm.original s (below n)) src.data.single q).resolve_right
    (fun t => SetTree.irrefl _ (t.1 ▸ n))
  exact ⟨fun t => lab.1.single z t ▸ q,fun t => src.data.single q t ▸ z⟩

#print axioms sibling_prefix
#print axioms sibling_edges

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
