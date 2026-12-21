import OneYTruth.WeakTR.PortData

/-! Encode the entire translated forest, including its roots. -/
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

def Encodes (K : Class₂ A) (p : Obj A) :=
  ∀ z, mem z p ↔ ∃ i j, z = pair i j ∧ K i j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Encodes.eq (p : Encodes K f) : lookup f = K := by
  funext i j
  apply propext
  rw [lookup,SetTree.entry_iff,p]
  constructor
  · rintro ⟨_,_,h,l⟩
    obtain ⟨rfl,rfl⟩ := pair_split h
    exact l
  exact fun a => ⟨_,_,rfl,a⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Encodes.unique (p : Encodes K f) (q : Encodes K g) : f = g :=
  SetTree.ext (fun z => (p z).trans (q z).symm)

theorem encode_tree (k : WRel K) (l : ∀ i j, K i j → mem i e ∧ mem j e)
    (n : mem e (omega A)) (cl : SetTree.Closed scene) (nums : mem (omega A) scene) :
    ∃ f, Encodes K f ∧ mem f scene := by
  obtain ⟨d,q⟩ := rows s e e
  have u := finite_num s n
  let S (z : Obj A) := ∃ i j, z = pair i j ∧ K i j
  have t : Wide S := by
    intro X Γ z c
    refine exObj s ?_
    intro Y Δ π m i h
    refine exObj s ?_
    intro Z Θ ρ r j w
    let v := h.comp (r.ground B)
    exact (Defined.arithmetic s ((c.comp ((m.trans r).ground B)).eq (v.pair w))).and (k v w)
  obtain ⟨f,v,w⟩ := SmallSet.select s t (finite_rows s u u q)
  have y : Encodes K f := by
    intro z
    rw [w]
    refine ⟨And.right,fun p => ⟨(q _).mpr ?_,p⟩⟩
    obtain ⟨_,_,rfl,h⟩ := p
    exact ⟨_,_,rfl,l _ _ h⟩
  refine ⟨f,y,cl.finite ?_ v⟩
  intro z h
  obtain ⟨_,_,rfl,g⟩ := (y _).mp h
  have a := cl.trans _ nums _ n
  exact cl.pair (cl.trans _ a _ (l _ _ g).1) (cl.trans _ a _ (l _ _ g).2)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem endpoints (r : AddressMap x u a b g e h) :
    ∀ i j, Bottom K g x u i j → mem i e ∧ mem j e := by
  rintro _ _ ⟨_,_,p,q⟩
  refine ⟨(r.pos.onto _).mpr ⟨_,p⟩,(r.pos.onto _).mpr ?_⟩
  rcases q with ⟨_,_,_,m⟩|⟨_,_,_,_,_,m⟩ <;> exact ⟨_,m⟩

theorem tree_graph (k : WRel K) (r : AddressMap x u a b g e h)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene) :
    ∃ f, Encodes (Bottom K g x u) f ∧ mem f scene :=
  encode_tree s (K:=Bottom K g x u) (bottom_low s k _ _ _) (endpoints r) r.size cl nums

#print axioms tree_graph
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
