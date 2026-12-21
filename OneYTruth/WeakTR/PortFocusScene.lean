import OneYTruth.WeakTR.PortDirectCharge

/-! Re-focusing at a shorter first row stays in the frozen scene and leaves one genuinely rooted prefix. -/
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
include cl nums

theorem Result.in_scene (p : Frame d p₀ f l₀)
    (v : Link f j u x) (r : Result p₀ f l₀ u x j t y)
    (a₀ : mem f scene) (b₀ : mem l₀ scene) : mem y scene := by
  obtain ⟨_,_,_,_,_,q,b,_,_,_,rfl,m,z,k⟩ := r
  have g := (packed_iff s).mp b
  have data := p.input v q
  have h := data.frame s g z k p m
  refine cl.pair (number_mem cl nums h.size) (cl.pair (h.parents_in_scene s cl nums)
    (cl.pair (h.full.in_scene s cl nums h.size ?_) (h.data.in_scene s cl nums h.size ?_)))
  · intro i w x
    obtain ⟨_,_,y,c⟩ := (Exact.get z |>.mp x).2
    have n := g.coordinates y
    exact data.column_inside s cl nums g a₀ n.1 n.2.1 c
  intro i w x
  obtain ⟨_,_,_,c⟩ := (Exact.get k |>.mp x).2
  exact (in_graph cl b₀ c).2

theorem Erase.in_scene (p : Frame d p₀ f l₀) (w : mem u d)
    (r : Erase p₀ f l₀ u y) (a₀ : mem f scene) (b₀ : mem l₀ scene) : mem y scene := by
  have h := r.frame s p w
  obtain ⟨_,_,_,rfl,_,z,k⟩ := r
  have h := Framed.unpack.mp h
  exact cl.pair (number_mem cl nums h.size) (cl.pair (h.parents_in_scene s cl nums)
    (cl.pair (h.full.in_scene s cl nums h.size
      (fun _ _ x => (in_graph cl a₀ (z.get.mp x).2).2)) (h.data.in_scene s cl nums h.size
      (fun _ _ x => (in_graph cl b₀ (k.get.mp x).2).2))))

omit cl nums in
theorem Result.rooted (p : Frame d p₀ f l₀) (m : mem u d)
    (k : Rooted (lookup p₀) d)
    (r : Result p₀ f l₀ u (zero A) j t y) :
    ∀ a p f l, y = Diagram a p f l → Rooted (lookup p) a := by
  obtain ⟨_,_,_,_,_,_,b,_,_,_,rfl,t,_⟩ := r
  intro _ _ _ _ eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  rw [Encodes.eq t]
  exact rooted_bottom s ((packed_iff s).mp b) p.tree m k

omit cl nums in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem scene_marked (o : Frozen K J b scene top good lib)
    (h : mem (Diagram d p₀ f l₀) scene) (n : Labelled (Diagram d p₀ f l₀)) :
    MarkedBy d l₀ top := by
  obtain ⟨_,_,_,r⟩ := state_data o.closed h
  refine ⟨o.ord,(o.coord _).mpr ⟨o.closed.empty,?_⟩,?_⟩
  · exact member_ord (omega_ord _) (full A A.raw.zero)
  rintro i m v ⟨k,p⟩
  exact (o.coord _).mpr ⟨(parts o.closed (in_graph o.closed r p).2).2,
    (Labelled.unpack.mp n) _ _ v ⟨_,p⟩⟩

#print axioms Result.rooted
#print axioms Result.in_scene
#print axioms scene_marked

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
