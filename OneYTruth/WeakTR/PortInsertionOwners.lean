import OneYTruth.WeakTR.PortInsertionView

/-! Owners of new chips lie in the template. Ownership of retained chips is unchanged. -/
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

variable {l₄ : Obj A}

variable (ins : Insertion d p₀ f l₀ u h m r p₄ W₂ l₄ g d' p₂ W₀ l₂)
include ins

variable (call₀ : Ordinary l₀ u) (st : Staff k₀ d p₀ f l₀ reds)
    (cutr : Within reds u reds')
include call₀

variable (sh : Insertion e p₁ f' l₁ v h' m r p₄ W₂ l₄ g' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (at₀ : D v u) (cuth : Within homes u homes') (tgt : Frame d' p₂ W₀ l₂)
    (ob : IsOrd b) (available : mem u homes → SizeAt f u b)
omit call₀
include sh dv at₀

include call₀ ob available

section
omit ins sh dv at₀ call₀ ob available s [Nonempty N] [Nonempty R] [Nonempty O]
variable (kp : Kept d p₀ f l₀ u d' p₂ W₀ l₂)
include kp

theorem Kept.earlier (a : mem i u) (e : lookup p₂ i j) : mem j u :=
  (member_ord kp.src.tree.ord kp.old).1 _ a _ (kp.tgt.tree.back (kp.newer a) e)

theorem Kept.viaF (a : mem i u) (h : ViaF (lookup p₂) l₂ i x) : ViaF (lookup p₀) l₀ i x :=
  ⟨(kp.same.parent a).mp h.1,(kp.kind (kp.earlier a h.1)).mp h.2⟩

theorem Kept.viaG (a : mem i u) (h : ViaG (lookup p₂) l₂ i x) : ViaG (lookup p₀) l₀ i x := by
  obtain ⟨_,p,k,v⟩ := h
  have l := kp.earlier a p
  exact ⟨_,(kp.same.parent a).mp p,(kp.kind l).mp k,kp.viaF l v⟩

theorem Kept.viaT (a : mem i u) (h : ViaT (lookup p₂) l₂ i x) : ViaT (lookup p₀) l₀ i x := by
  obtain ⟨_,p,k,v⟩ := h
  have l := kp.earlier a p
  exact ⟨_,(kp.same.parent a).mp p,(kp.kind l).mp k,kp.viaG l v⟩

theorem Kept.belongs (a : mem i u) (h : Belongs (lookup p₂) l₂ i x) :
    Belongs (lookup p₀) l₀ i x := by
  rcases h with ⟨k,p⟩|⟨k,p⟩
  · exact .inl ⟨(kp.kind a).mp k,kp.viaF a p⟩
  exact .inr ⟨(kp.kind a).mp k,kp.viaG a p⟩
end

omit [Nonempty N] [Nonempty R] sh dv at₀ call₀ ob available in

theorem Insertion.owner_late (p : Offset g i y) (k : Belongs (lookup p₂) l₂ y x) :
    ¬mem x u := by
  intro n
  apply (offset_suffix s ins.sc).lower p
  rcases k with ⟨a,q,_⟩|⟨a,_,q,h,l,_⟩
  · exact ins.off_old s n q (.inl (.inl a))
  exact ins.off_old s (ins.off_old s n l (.inl (.inl h))) q (.inl (.inr a))



theorem Insertion.suffix_owned (p : Offset g' i j) (q : Offset g i y)
    (t : AppendMap D v g' g z x) (e : Owned W₀ y x c) : Owned W₁ j z c := by
  intro a b
  rw [ins.suffix_links s call₀ sh dv at₀ ob available p q]
  simp_rw [e a]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,r⟩
    exact ⟨u,(ins.spine s sh dv at₀).inj (sh.tables s).tree.ord r t⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,⟨a,rfl⟩,t⟩

#print axioms Insertion.suffix_owned

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
