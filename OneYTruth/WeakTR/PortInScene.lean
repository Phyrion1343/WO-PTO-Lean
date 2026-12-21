import OneYTruth.WeakTR.PortSceneCopy
import OneYTruth.WeakTR.PortTree
import OneYTruth.WeakTR.PortFrame

/-! A closed scene contains the standalone forest of an isolated suffix. Labels and non-address letters come from actual data. -/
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


variable (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
include cl

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem state_data (v : mem (Diagram d p₀ f l₀) scene) :
    mem d scene ∧ mem p₀ scene ∧ mem f scene ∧ mem l₀ scene :=
  ⟨(parts cl v).1,(parts cl (parts cl v).2).1,parts cl (parts cl (parts cl v).2).2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem in_reverse (p : mem g scene) (w : Word (zero A) b f)
    (l : ∀ x y, K x y → mem x scene) (t : Transport Eq K f g)
    (k : ∀ a b i, mem (triple a b (Addr i)) f → ∃ j, K i j) : mem f scene := by
  refine cl.finite ?_ w.finite
  intro z v
  obtain ⟨a,c,y,rfl,_⟩ := w.bounded _ v
  by_cases h : ∃ i, y = Addr i
  · obtain ⟨i,rfl⟩ := h
    obtain ⟨j,m⟩ := k _ _ _ v
    have u : mem (triple a c (Addr j)) g :=
      t.spec.mpr ⟨_,_,_,v,rfl,rfl,.inl ⟨_,_,rfl,rfl,m⟩⟩
    obtain ⟨x,y,_⟩ := in_word cl p u
    exact cl.pair x (cl.pair y (cl.pair cl.empty (l _ _ m)))
  exact cl.trans _ p _ (t.spec.mpr ⟨_,_,_,v,rfl,rfl,.inr ⟨fun i e => h ⟨i,e⟩,rfl⟩⟩)

include nums

theorem Total.in_scene (h : Total f d) (n : mem d (omega A))
    (l : ∀ i z, lookup f i z → mem z scene) : mem f scene := by
  obtain ⟨y,u,v⟩ := graph s (D:=lookup f)
    (fun i z => Defined.arithmetic s ((Expr.const _ f).entry i z)) (finite_num s n) h.2
  obtain rfl := h.1.unique v
  exact Exact.inside cl u v (number_mem cl nums n) fun i z _ => l i z

theorem Frame.parents_in_scene (h : Frame d p₀ f l₀) : mem p₀ scene := by
  have bounds : ∀ i j, lookup p₀ i j → mem i d ∧ mem j d := by
    intro i j v
    have l := (h.edges.get.mp v).1
    exact ⟨l,h.tree.inside _ _ l v⟩
  obtain ⟨q,t,c⟩ := encode_tree s (K:=lookup p₀) h.tree.low bounds h.size cl nums
  have e : Encodes (lookup p₀) p₀ := by
    intro z
    rw [h.edges z]
    constructor
    · rintro ⟨i,j,rfl,_,v⟩
      exact ⟨_,_,rfl,v⟩
    rintro ⟨i,j,rfl,v⟩
    exact ⟨_,_,rfl,(bounds _ _ v).1,v⟩
  rwa [e.unique t]

#print axioms Frame.parents_in_scene

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
