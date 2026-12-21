import OneYTruth.WeakTR.PortSuffix

/-! Old nodes of the uncompressed position are preserved by (2). -/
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

structure Preserved (p f l u p' f' l' : Obj A) : Prop where
  parent : ∀ {i v}, mem i u → (lookup p' i v ↔ lookup p i v)
  word : ∀ {i v}, mem i u → (lookup f' i v ↔ lookup f i v)
  label : ∀ {i v}, mem i u → (lookup l' i v ↔ lookup l i v)

variable (r₀ : AddressMap x u a b g e h)
include r₀

omit [Nonempty R] in
theorem bottom_initial_iff (o : Preorder K d) (q : mem u d) (m : mem i u) :
    Bottom K g x u i v ↔ K i v := by
  constructor
  · rintro ⟨k,j,p,l⟩
    obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order p (r₀.initial s m))
    rcases l with ⟨_,_,k',w⟩|⟨_,_,_,t,_⟩
    · have y := (r₀.coordinates w).2.1
      obtain rfl := r₀.pos.domain.single w (r₀.initial s y)
      exact k'
    exact (SetTree.zero _ _ t.1).elim
  exact bottom_initial s o r₀ q m

omit [Nonempty R] in
theorem preserved (o : Preorder (lookup p₀) d) (q : mem u d)
    (z₀ : Edges p₀ g x u p₁) (z₁ : Builds f g h t x u e f') (z₂ : Labels t₀ g e t₁) :
    Preserved p₀ f t₀ u p₁ f' t₁ := by
  constructor
  · intro i v m
    rw [Encodes.eq z₀]
    exact bottom_initial_iff s r₀ o q m
  · intro i v m
    rw [assembled r₀ z₁ (r₀.initial s m)]
    exact ⟨fun q => q.elim And.right (fun g => (SetTree.irrefl _ g.1).elim),
      fun h => .inl ⟨rfl,h⟩⟩
  · intro i v m
    exact label_at r₀ z₂ (r₀.initial s m)

theorem filled (p : Input f d x u j a t) (q : Builds f g h t x u e f') :
    MapOn (lookup f') e := by
  intro v l
  obtain ⟨w,m,n⟩ := p.onDomain s r₀ v l
  exact ⟨w,(Exact.get q).mpr ⟨l,m⟩,fun z k => n _ ((Exact.get q).mp k).2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem labeled (p : MapOn (lookup t₀) u) (q : Labels t₀ g e t₁) :
    MapOn (lookup t₁) e := by
  intro v l
  obtain ⟨w,m,n⟩ := dataMap r₀ p v l
  exact ⟨w,(Exact.get q).mpr ⟨l,m⟩,fun z k => n _ ((Exact.get q).mp k).2⟩

#print axioms preserved
#print axioms filled
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
