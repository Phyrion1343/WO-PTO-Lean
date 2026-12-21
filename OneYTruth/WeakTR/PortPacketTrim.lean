import OneYTruth.WeakTR.PortPacketShield

/-! Trimming or grafting outside the sleeping prefix preserves its boundary. -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Nap.keep (q : Nap p₀ l₀ r k₀ z) (o : IsOrd z)
    (par : ∀ i j, Span r z i → lookup p₀ i j → lookup p₁ i j)
    (lab : ∀ i y, Span r z i → lookup l₀ i y → lookup l₁ i y) :
    Nap p₁ l₁ r k₀ z := by
  have it : Intact Eq p₀ l₀ p₁ l₁ r z := by
    refine ⟨fun _ _ => ⟨_,rfl⟩,?_,?_,?_,?_⟩
    · rintro _ _ _ _ rfl rfl v; exact v
    · rintro _ _ _ _ rfl rfl v; exact v
    · rintro _ _ _ _ rfl rfl v; exact par _ _ v
    rintro _ _ _ rfl v; exact lab _ _ v
  exact it.nap o q (.inr rfl) rfl rfl (fun _ _ _ a b => a.symm.trans b)

theorem Sleeping.trim (nap : Sleeping d p₀ l₀ r k₀ z) (src : Frame d p₀ f l₀)
    (n : mem z u) (m : mem u d)
    (q : Exact (lookup p₀) u p₁) (lab : TrimLabels p₀ l₀ u b l₁) :
    Sleeping u p₁ l₁ r k₀ z := by
  have o := member_ord src.tree.ord m
  have oz := member_ord o n
  refine ⟨n,nap.2.1.keep oz ?_ ?_,?_⟩
  · exact fun _ _ l p => q.get.mpr ⟨l.2.up o n,p⟩
  · intro i y l p
    exact (lab.keep src (l.2.up o n) (fun a => nap.2.2 _ _ m n a l)).mpr p
  exact fun i j t l v => nap.2.2 i j (src.tree.ord.1 _ m _ t) l (q.get.mp v).2

theorem Sleeping.install (nap : Sleeping d p₀ l₀ r k₀ z) (src : Frame d p₀ f l₀)
    (n : mem z u) (m : mem u d) (scale : SumScale u d' g e)
    (q : GraftEdges p₀ p₂ u g p₁) (lab : GraftData l₀ l₂ u g e l₁) :
    Sleeping e p₁ l₁ r k₀ z := by
  have o := member_ord src.tree.ord m
  have oz := member_ord o n
  have t := scale.start.down scale.ord n
  refine ⟨t,nap.2.1.keep oz ?_ ?_,?_⟩
  · intro i j l p
    rw [Encodes.eq q]
    exact .inl ⟨l.2.up o n,p⟩
  · exact fun _ _ l p => (Exact.get lab).mpr
      ⟨l.2.up scale.ord t,.inl ⟨l.2.up o n,p⟩⟩
  intro i j _ l p v
  rw [Encodes.eq q] at p
  rcases p with ⟨a,b⟩|⟨_,_,⟨_,a⟩|⟨_,_,a⟩⟩
  · exact nap.2.2 _ _ (src.tree.ord.1 _ m _ a) l b v
  · exact nap.2.2 _ _ m n a v
  exact opposite (member_ord scale.ord (scale.bound a).2.2) (scale.bound a).2.1 (v.2.up o n)
end

#print axioms Sleeping.install

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
