import OneYTruth.WeakTR.PortWordStep

/-! Point labels follow their columns, with the tail mark intact. -/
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

def DataAt (f g v z : Obj A) := ∃ k i, lookup g (pair k i) v ∧ lookup f i z

theorem dataAt_low (f₀ : Shown B Γ p) (g₀ : Shown B Γ q) (v₀ : Shown B Γ l) (z₀ : Shown B Γ α) :
    Defined B Γ (fun τ => DataAt (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry ((h1.comp (m2.ground B)).pair h2) (v₀.comp ((m1.trans m2).ground B))))
      (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry h2 (z₀.comp ((m1.trans m2).ground B))))))

theorem dataAt_rel (f g : Obj A) : WRel (DataAt f g) :=
  fun x y => dataAt_low s (.const _ _) (.const _ _) x y

variable (r₀ : AddressMap x u a b g e h)
include r₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem dataMap (l : MapOn (lookup f) u) : MapOn (DataAt f g) e := by
  intro v t
  obtain ⟨_,y⟩ := (r₀.pos.onto _).mp t
  obtain ⟨k,i,rfl,_,m,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain y)
  obtain ⟨w,q,j⟩ := l _ m
  refine ⟨_,⟨_,_,y,q⟩,?_⟩
  rintro z ⟨_,_,p,r⟩
  obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order p y)
  exact j z r

theorem data_graph (l : MapOn (lookup f) u) (cl : SetTree.Closed scene)
    (nums : mem (omega A) scene) (v : mem f scene) :
    ∃ w, Exact (DataAt f g) e w ∧ mem w scene := by
  obtain ⟨w,p,q⟩ := graph s (D:=DataAt f g) (dataAt_rel s _ _)
    (finite_num s r₀.size) (dataMap r₀ l)
  refine ⟨w,q,q.inside cl p (cl.trans _ nums _ r₀.size) ?_⟩
  rintro _ _ _ ⟨_,_,_,m⟩
  exact (in_graph cl v m).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem label_at (q : Exact (DataAt f g) e w) (t : lookup g (pair k i) v) :
    lookup w v z ↔ lookup f i z := by
  rw [q.get]
  constructor
  · rintro ⟨_,_,_,p,r⟩
    obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order t p)
    exact r
  exact fun m => ⟨(r₀.pos.onto _).mpr ⟨_,t⟩,_,_,t,m⟩

omit r₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.labels (r : Rehang u a a' b b' g g' e e' h h')
    (p : Exact (DataAt f g) e w) (q : Exact (DataAt f g') e' w') (m : Hang g g' y z) :
    lookup w' y v ↔ lookup w z v := by
  obtain ⟨_,_,_,_,i,j⟩ := m
  rw [label_at r.small q i,label_at r.large p j]

#print axioms data_graph
#print axioms Rehang.labels
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
