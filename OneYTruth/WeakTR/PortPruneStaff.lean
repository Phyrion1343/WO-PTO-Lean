import OneYTruth.WeakTR.PortPrune

/-! A visible last-column deletion preserves complete dormant groups and working leaves. -/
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


variable (cut : Prune d p₀ f l₀ u m p₂ W₀ l₂) (cuth : Within homes u homes')
    (cutr : Within reds u reds')

variable (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (st : Staff k₀ d p₀ f l₀ reds) (vis : ¬Dormant k₀ d p₀ f l₀ reds u)
include cut

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Prune.viaF (a : mem i u) (h : ViaF (lookup p₂) l₂ i x) : ViaF (lookup p₀) l₀ i x :=
  ⟨(cut.par.get.mp h.1).2,(cut.lab.kind (cut.tgt.tree.inside _ _ a h.1)).mpr h.2⟩

theorem Prune.viaG (a : mem i u) (h : ViaG (lookup p₂) l₂ i x) : ViaG (lookup p₀) l₀ i x := by
  obtain ⟨_,p,k,v⟩ := h
  have l := cut.tgt.tree.inside _ _ a p
  exact ⟨_,(cut.par.get.mp p).2,(cut.lab.kind l).mpr k,cut.viaF l v⟩

theorem Prune.viaT (a : mem i u) (h : ViaT (lookup p₂) l₂ i x) : ViaT (lookup p₀) l₀ i x := by
  obtain ⟨_,p,k,v⟩ := h
  have l := cut.tgt.tree.inside _ _ a p
  exact ⟨_,(cut.par.get.mp p).2,(cut.lab.kind l).mpr k,cut.viaG l v⟩

theorem Prune.belongs (a : mem i u) (h : Belongs (lookup p₂) l₂ i x) :
    Belongs (lookup p₀) l₀ i x := by
  rcases h with ⟨k,p⟩|⟨k,p⟩
  · exact .inl ⟨(cut.lab.kind a).mpr k,cut.viaF a p⟩
  exact .inr ⟨(cut.lab.kind a).mpr k,cut.viaG a p⟩

include cutr st vis

omit st in
theorem Prune.survives (r : mem x reds') (p : Rest d p₀ f l₀ x k₀ z) :
    Rest u p₂ W₀ l₂ x k₀ z := by
  obtain ⟨h,n⟩ := (cutr _).mp r
  exact p.trim cut.src (p.1.after cut.src cut.tip.1.1
    (fun q => vis ⟨_,_,h,p,q⟩) n) cut.tip.1.1 cut.par cut.wd cut.lab

theorem Prune.staff : Staff k₀ u p₂ W₀ l₂ reds' := by
  intro x r
  obtain ⟨z,p,v⟩ := st _ ((cutr _).mp r).1
  refine ⟨_,cut.survives cutr vis r p,?_⟩
  rintro i ⟨n,l,q,t⟩ j y w
  exact v _ ⟨cut.old n,l,(cut.lab.kind n).mpr q,cut.viaG n t⟩ _ (cut.old y) (cut.par.get.mp w).2

theorem Prune.rest (r : mem x reds') (p : Rest u p₂ W₀ l₂ x k₀ z) :
    Rest d p₀ f l₀ x k₀ z := by
  obtain ⟨_,q,_⟩ := st _ ((cutr _).mp r).1
  have t := cut.survives cutr vis r q
  obtain rfl := t.1.2.1.end_unique p.1.2.1 (member_ord cut.tgt.tree.ord t.1.1)
    (member_ord cut.tgt.tree.ord p.1.1)
  exact q
end

#print axioms Prune.staff
#print axioms Prune.rest

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
