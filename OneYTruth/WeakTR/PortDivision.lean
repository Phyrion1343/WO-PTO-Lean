import OneYTruth.WeakTR.PortReplicaRows

/-! Sibling copies as maps of whole rows. The first coordinate of a copied column is the copy number. -/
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
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (lg : AddressMap x d c a' g d' h)
include lg

structure Division (d p f l x m c a g h e q w t : Obj A) : Prop where
  src : Frame d p f l
  ex : Exposed d p l x m
  lock : x = zero A → c = zero A
  map : AddressMap x d c a g e h
  ed : SiblingEdges p g h q
  wd : SiblingWords f g h e w
  lab : SiblingData l g x m e t
  tgt : Frame e q w t

variable (div₀ : Division d p₀ f l₀ x m c a' g h d' p₂ W₀ l₂)
omit lg
include div₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Division.rewrite : Rewrite d p₀ l₀ d' p₂ l₂ x :=
  .inr ⟨_,_,_,_,_,div₀.ex,div₀.lock,div₀.map,div₀.ed,div₀.lab⟩

theorem Division.rep (n : Le k c) :
    Replica (Image h k) d p₀ f l₀ d' p₂ W₀ l₂ :=
  sibling_replica s div₀.src div₀.ex div₀.map div₀.wd div₀.lab div₀.ed n

theorem Division.change (a : Image h k y v) (q : lookup f y w) (r : lookup W₀ v t) :
    Transport Eq (Image h k) w t := by
  obtain ⟨_,_,z⟩ := div₀.src.words.2 _ _ q
  obtain ⟨_,p,_,u⟩ := div₀.wd.change s div₀.src div₀.map a q z
  obtain rfl := div₀.tgt.full.single p r
  exact u

theorem Division.localAt (p : Image h k y v) (l : LocalAt b f l₀ y) :
    LocalAt b W₀ l₂ v := by
  have rp := div₀.rep s ((div₀.map.eq _ _ _).mp p).1
  obtain ⟨t,⟨_,_,e,m,u⟩,q⟩ := l
  refine ⟨rp.kind p t,⟨_,_,rp.size p e,m,u⟩,?_⟩
  rintro i w z r ⟨_,_,a,b⟩
  obtain ⟨_,j⟩ := div₀.src.word (rp.ends p).1
  obtain ⟨_,_,_,a,rfl,rfl,⟨_,_,_,e,_⟩|⟨n,rfl⟩⟩ :=
    (div₀.change s p j r).spec.mp a
  · exact .inl ⟨_,e⟩
  obtain ⟨sz,w⟩ := (q i _ _ j ⟨_,_,a,b⟩).resolve_left (fun ⟨_,e⟩ => n _ e)
  exact .inr ⟨rp.size p sz,w⟩

omit [Nonempty R] in
theorem Division.rest (p : Image g k y v) (nap : Rest d p₀ f l₀ y k₀ z) :
    ∃ w, Image g k z w ∧ Rest d' p₂ W₀ l₂ v k₀ w :=
  copy_rest s div₀.map (.inl ⟨_,div₀.ed,div₀.lab⟩) div₀.src div₀.tgt (.inl div₀.wd)
    nap (nap.1.split div₀.src div₀.ex) nap.1.1 (.inr rfl) p
    (fun _ q => (SetTree.irrefl _ ((Exact.get div₀.src.edges).mp q).1).elim)

omit [Nonempty R] in
theorem Division.mirror_parent (p : Image h k y v) :
    lookup p₂ v w ↔ ∃ z, lookup p₀ y z ∧ Image h k z w := by
  rw [Encodes.eq div₀.ed,sibling_iff s div₀.src div₀.map p]

#print axioms Division.rest
#print axioms Division.localAt

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
