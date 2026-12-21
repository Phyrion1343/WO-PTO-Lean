import OneYTruth.WeakTR.PortSeparateHeat

/-! Private answers and formal requests are invariant under renaming real addresses. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.off_part (p : Transport Eq D w z) (n : ∀ i, x ≠ Addr i) :
    Part w j a b x ↔ Part z j a b x := by
  constructor
  · rintro ⟨h,l⟩
    exact ⟨p.spec.mpr ⟨_,_,_,h,rfl,rfl,.inr ⟨n,rfl⟩⟩,l⟩
  rintro ⟨h,l⟩
  obtain ⟨_,_,_,m,rfl,rfl,⟨_,_,_,k,_⟩|⟨_,e⟩⟩ := p.spec.mp h
  · exact (n _ k).elim
  exact ⟨e.symm ▸ m,l⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.outside (p : Transport Eq D w z) (n : Outside x)
    (q : AtPos z j x) : AtPos w j x := by
  obtain ⟨_,_,h⟩ := q
  exact ⟨_,_,(Transport.off_part p n.ne).mpr h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.request (p : Transport Eq D w z) (l : OnLetters D w)
    (h : Tender J a z j b v) : Tender J a w j b v := by
  rcases h with ⟨_,⟨_,_,_,_,_,t,c,y,e⟩,r⟩|⟨n,k,u,m,t,r⟩
  · exact .inl ⟨_,⟨_,_,_,_,_,(Transport.off_part p (private_ne _ _)).mpr t,c,y,e⟩,r⟩
  refine .inr ⟨n,k.imp (Transport.outside p (.inl rfl))
    (Transport.outside p (.inr (.inl rfl))),u,m,?_,r⟩
  rintro i x ⟨_,_,q,g⟩
  obtain ⟨_,a⟩ := l _ _ _ q
  exact t _ _ (Transport.send p a ⟨_,_,q,g⟩)

variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Columns D d f l₀ d' f' l₁)
include src raw col

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.awake {o : Obj A} (p : D u v) (t : Awake o f' v) : Awake o f u := by
  rcases t with t|⟨_,_,h⟩
  · exact .inl t
  obtain ⟨_,h,_⟩ := (col.links src raw p).mp h
  exact .inr ⟨_,_,h⟩

omit raw in
theorem Columns.request (p : D u v) (t : lookup f u w) (q : lookup f' v z)
    (g : Guards z) (n : Tender J a z j b y) :
    Guards w ∧ Tender J a w j b y := by
  have h := col.word p t q
  refine ⟨⟨src.initial s t,?_⟩,Transport.request h (col.on src t) n⟩
  exact fun _ _ _ _ _ e => g.2 _ _ _ _ _ ((Transport.off_part h (private_ne _ _)).mp e)

#print axioms Columns.request

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
