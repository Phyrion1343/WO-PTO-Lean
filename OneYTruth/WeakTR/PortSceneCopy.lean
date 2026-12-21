import OneYTruth.WeakTR.PortClosed

/-! The words of the actual copy list belong to the closure scene. In particular its full unprojected tail is available for the frozen library. -/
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

variable (cl : SetTree.Closed scene)
include cl

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem in_move (p : mem f scene) (u : IsFinite g)
    (l : ∀ x y, K x y → mem y scene) (t : Transport Eq K f g) : mem g scene := by
  refine cl.finite ?_ u
  intro z v
  obtain ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,w⟩ := (t _).mp v
  obtain ⟨i,j,y⟩ := in_word cl p m
  refine cl.pair i (cl.pair j ?_)
  rcases w with ⟨_,_,rfl,rfl,h⟩|⟨_,rfl⟩
  · exact cl.pair cl.empty (l _ _ h)
  exact y

variable (nums : mem (omega A) scene)
include nums
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem number_mem (l : mem i (omega A)) : mem i scene := cl.trans _ nums _ l

variable (r₀ : AddressMap x u a b g e h)
include r₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.inside (p : Image h k i v) : mem v scene := by
  obtain ⟨_,n,⟨_,rfl⟩|⟨_,t⟩⟩ := (r₀.eq _ _ _).mp p
  · exact cl.trans _ (number_mem cl nums r₀.old) _ n
  exact cl.trans _ (number_mem cl nums r₀.size) _ ((r₀.pos.onto _).mpr ⟨_,t⟩)

variable (p₀' : Input f d x u j a t) (f₀ : mem f scene)
include p₀' f₀

theorem Input.shift_inside (n : Le k a) (l : Le i u) (p : lookup f i w)
    (q : Transport Eq (Image h k) w z) : mem z scene := by
  obtain ⟨_,_,c⟩ := p₀'.words.2 _ _ p
  have v := moved_word s c (image_low s _ _) (r₀.single _) (p₀'.defined r₀ n l p) q
  exact in_move cl (in_graph cl f₀ p).2 v.finite (fun _ _ o => r₀.inside cl nums o) q

theorem Input.column_inside (n : Le k a) (l : mem i u) (q : Column f h t x u k i z) :
    mem z scene := by
  rcases q with ⟨_,v⟩|⟨_,⟨_,_,m,y⟩|⟨rfl,k',r,p,c,w,w',y,b',m,v,f',l',o,g⟩⟩
  · exact (in_graph cl f₀ v).2
  · exact p₀'.shift_inside s cl nums r₀ f₀ n (.inl l) m y
  have k₀ : Le k' a := .inl (n.down r₀.count p.1)
  have y₀ := p₀'.shift_inside s cl nums r₀ f₀ k₀ (.inr rfl) v o
  obtain ⟨_,b,v₀⟩ := p₀'.words.2 _ _ v
  have w₀ := moved_word s v₀ (image_low s _ _) (r₀.single _) (p₀'.defined r₀ k₀ (.inr rfl) v) o
  obtain ⟨_,u',_,_,h⟩ := p₀'.pay
  obtain rfl := p₀'.words.1 _ _ _ u' v
  have fit := (v₀.span h).2.down v₀.finish (p₀'.cuts.at_index c).2.1
  exact in_splice s cl y₀ (in_graph cl f₀ m).2 w₀ f' (.inl fit) l' g

theorem Input.table_inside (v : IsFinite f') (k : Exact (ValueAt f g h t x u) e f') :
    mem f' scene := by
  refine k.inside cl v (number_mem cl nums r₀.size) ?_
  rintro _ _ _ ⟨_,_,p,y⟩
  exact p₀'.column_inside s cl nums r₀ f₀ (r₀.coordinates p).1 (r₀.coordinates p).2.1 y

#print axioms Input.table_inside
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
