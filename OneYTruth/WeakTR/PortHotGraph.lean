import OneYTruth.WeakTR.PortHotBuild

/-! Build the internal table of hot words without any upper bound on the old endpoints. -/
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

variable (frm : Frame d p₀ f l₀) (fire : Firing d p₀ f l₀ u x c)
    (r₀ : AddressMap x u a b g e h)
include frm fire

include r₀

theorem Firing.maps : MapOn (HotValue f l₀ c g h x) e := by
  intro v m
  obtain ⟨_,p⟩ := (r₀.pos.onto _).mp m
  obtain ⟨_,_,rfl,n,l,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain p)
  obtain ⟨_,q,_⟩ := fire.build s frm r₀ n l
  refine ⟨_,⟨_,_,p,q⟩,?_⟩
  rintro _ ⟨_,_,k,t⟩
  obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order p k)
  exact t.unique s frm r₀ n q

theorem Firing.graph : ∃ w, HotWords f l₀ c g h x e w := by
  obtain ⟨_,_,q⟩ := Forest.graph s (D:=HotValue f l₀ c g h x) (hotValue_rel s _ _ _ _ _ _)
    (finite_num s r₀.size) (fire.maps s frm r₀)
  exact ⟨_,q⟩

variable (hot₀ : HotWords f l₀ c g h x e f')
include hot₀

omit frm fire in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem HotWords.get (p : lookup g (pair k i) v) :
    lookup f' v w ↔ HotColumn f l₀ c h x k i w := by
  rw [Exact.get hot₀]
  constructor
  · rintro ⟨_,_,_,q,r⟩
    obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order p q)
    exact r
  exact fun q => ⟨(r₀.pos.onto _).mpr ⟨_,p⟩,_,_,p,q⟩

theorem HotWords.words : HasWords f' e := by
  have p := Exact.total hot₀ (fire.maps s frm r₀)
  refine ⟨fun _ _ _ a b => p.single a b,?_⟩
  intro i w q
  obtain ⟨n,_,_,l,r⟩ := (Exact.get hot₀).mp q
  obtain ⟨a,b,_⟩ := r₀.coordinates l
  obtain ⟨_,u,v⟩ := fire.build s frm r₀ a b
  obtain rfl := r.unique s frm r₀ a u
  exact ⟨n,v⟩

theorem HotWords.tables (p : Edges p₀ g x u p₁) (l : Labels l₀ g e l₁) :
    Tables e p₁ f' l₁ := by
  have k := fire.payment frm
  have n := fire.1.1.1
  refine ⟨r₀.size,?_,?_,Exact.total hot₀ (fire.maps s frm r₀),
    Exact.total l (dataMap r₀ (frm.data.restrict frm.tree.ord n)),hot₀.words s frm fire r₀⟩
  · apply Exact.entries (K:=Bottom (lookup p₀) g x u)
    intro z
    rw [show mem z p₁ ↔ _ from p z]
    constructor
    · rintro ⟨i,v,rfl,m⟩
      exact ⟨_,_,rfl,(endpoints r₀ _ _ m).1,m⟩
    rintro ⟨_,_,rfl,_,m⟩
    exact ⟨_,_,rfl,m⟩
  rw [Encodes.eq p]
  exact bottom_order s frm.tree r₀ n (frm.path _ _ _ k)

#print axioms HotWords.tables
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
