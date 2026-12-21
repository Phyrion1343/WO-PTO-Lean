import OneYTruth.WeakTR.PortOrdMarks
import OneYTruth.WeakTR.PortLast

/-! History projection for the two changes of focus in §2.3. The visible spine is embedded into the actual diagram. -/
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


/-- The graph maps the standalone columns of a hidden forest back into
the physical forest. Its roots have precisely the indicated host. -/
structure Parcel (E : Class₂ A) (u d p f l e q w t : Obj A) : Prop where
  low : WRel E
  single : Single E
  ends : ∀ {i v}, E i v → mem i d ∧ mem v e
  all : ∀ i, mem i d → ∃ v, E i v
  lt : ∀ {i j v z}, E i v → E j z → (mem i j ↔ mem v z)
  parent : ∀ {i v z}, E i v → (lookup q v z ↔
    (RootAt p i ∧ z = u) ∨ ∃ j, lookup p i j ∧ E j z)
  label : ∀ {i v z}, E i v → lookup l i z → lookup t v z
  word : ∀ {i v x y}, E i v → lookup f i x → lookup w v y → Transport Eq E x y

def Occupies (D : Class₂ A) (p i u e q w t y : Obj A) :=
  ∃ d r f l h, y = Diagram d r f l ∧ Frame d r f l ∧ mem (zero A) d ∧
    Parcel (Image h (zero A)) u d r f l e q w t ∧
    ∀ v, (∃ j, Image h (zero A) j v) ↔ mem v e ∧ Hidden D p q i v

def Receipt (J D : Class₂ A) (scene g h a p i u e q w t m n : Obj A) :=
  (m = n ∧ ∀ v, mem v e → ¬ Hidden D p q i v) ∨
    ∃ y, Occupies D p i u e q w t y ∧ Bill J scene g h a y m n

structure Projection (J D : Class₂ A) (scene g h a d p f l e q w t : Obj A) : Prop where
  vis : Frame d p f l
  raw : Frame e q w t
  spine : Spine D d p e q
  cover : ∀ v, mem v e → (∃ i, D i v) ∨ ∃ i, Hidden D p q i v
  word : ∀ {i v x y}, D i v → lookup f i x → lookup w v y → Transport Eq D x y
  kind : ∀ {i v k}, D i v → Kind t v k → Kind l i k
  charge : ∀ {i v m n}, D i v → MarkAt t v m → MarkAt l i n →
    Receipt J D scene g h a p i v e q w t m n

def Project (J : Class₂ A) (scene g h a x y : Obj A) :=
  ∃ d p f l e q w t r, x = Diagram e q w t ∧ y = Diagram d p f l ∧
    Projection J (Image r (zero A)) scene g h a d p f l e q w t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Framed.unpack : Framed (Diagram d p₀ f l₀) ↔ Frame d p₀ f l₀ := by
  constructor
  · rintro ⟨_,_,_,_,q,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj q
    exact h
  exact fun h => ⟨_,_,_,_,rfl,h⟩

variable (pr : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Projection.no_debt (t : D i v) (x : MarkAt l₁ v m)
    (y : ∀ z, mem z e → ¬ Hidden D p₀ p₁ i z) : MarkAt l₀ i m := by
  obtain ⟨n,k⟩ := pr.vis.mark (pr.spine.ends t).1
  rcases pr.charge t x k with ⟨rfl,_⟩|⟨_,⟨_,_,_,_,_,_,_,l,p,c⟩,_⟩
  · exact k
  obtain ⟨z,q⟩ := p.all _ l
  obtain ⟨r,s⟩ := (c z).mp ⟨_,q⟩
  exact (y _ r s).elim

theorem Projection.bare (t : D i v) (m : Bare e p₁ l₁ v) : Bare d p₀ l₀ i := by
  refine ⟨pr.spine.last pr.vis.tree t m.1,?_⟩
  intro j r
  obtain ⟨w,b⟩ := pr.spine.all j (r.inside (pr.spine.ends t).1 pr.vis.tree.inside)
  exact pr.no_debt b (m.2 _ (pr.spine.up s pr.vis.tree pr.raw.tree t b r))
    (fun _ l k => Spine.clean pr.raw.tree t m.1 r l k)

#print axioms Projection.bare

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
