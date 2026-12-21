import OneYTruth.WeakTR.PortBridgeList

/-! §1.2 equation (1). Words indexed by the ordinary points and the carrier chips determine actual real edges, and no others. -/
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

def Link (f i x y : Obj A) := ∃ w, lookup f x w ∧ Address w i y

def Meets (f j x y : Obj A) := ∀ i, mem (zero A) i → mem i j → Trace (Link f i) x y

def Chains (f : Obj A) := ∀ x y j, Link f j x y → Meets f j x y

def HasWords (f d : Obj A) :=
  (∀ x w v, lookup f x w → lookup f x v → w = v) ∧
  ∀ x w, lookup f x w → mem x d ∧ ∃ e, Word (zero A) e w

def Earlier (f d : Obj A) := ∀ x y j, Link f j x y → mem x d ∧ mem y x

theorem link_def (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (x₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Link (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (Defined.arithmetic s ((f₀.comp (m1.ground B)).entry (x₀.comp (m1.ground B)) h1))
      (address_def s h1 (i₀.comp (m1.ground B)) (y₀.comp (m1.ground B)))))

theorem link_low (f i : Obj A) : WRel (Link f i) :=
  fun x y => link_def s (.const _ _) (.const _ _) x y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Link.address (p : HasWords f d) (c : lookup f x w) :
    Link f i x y ↔ Address w i y := by
  constructor
  · rintro ⟨_,h,l⟩
    exact p.1 _ _ _ h c ▸ l
  exact fun h => ⟨_,c,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem HasWords.single (p : HasWords f d) (i : Obj A) : Single (Link f i) := by
  rintro x y z ⟨v,h,r⟩ ⟨w,t,k⟩
  obtain rfl := p.1 _ _ _ h t
  obtain ⟨_,_,q⟩ := p.2 _ _ h
  exact Address.unique q r k

def BelowAt (f u i x y : Obj A) := mem x u ∧ Link f i x y

theorem HasWords.row (p : HasWords f d) (a₀ : Earlier f d) (o : IsOrd u) (i : Obj A) :
    Row (BelowAt f u i) u :=
  ⟨o,fun x y => (Defined.arithmetic s (x.mem (.const _ _))).and (link_low s _ _ x y),
    fun _ _ _ a b => p.single i a.2 b.2,fun _ _ _ a => (a₀ _ _ _ a.2).2⟩

theorem Chains.payer (h : Chains f) (p : HasWords f d) (c : Earlier f d)
    (o : IsOrd u) (q : Link f j u x) (l : mem (zero A) i) (r : mem i j) :
    ∃ y, Link f i u y ∧ mem y u ∧ Trace (BelowAt f u i) y x := by
  have a := h _ _ _ q _ l r
  obtain ⟨e,t,v⟩ := ordinal_next o
  have inside : Internal (Link f i) e :=
    fun _ _ m h => t.1 _ m _ (c _ _ _ h).2
  obtain ⟨y,z,w⟩ := (a.first s inside v.1 (link_low s _ _)).resolve_left
    (fun b => SetTree.irrefl _ (b ▸ (c _ _ _ q).2))
  have b := (c _ _ _ z).2
  have low : Internal (Link f i) u :=
    fun _ _ m h => o.1 _ m _ (c _ _ _ h).2
  refine ⟨_,z,b,?_⟩
  exact w.induct s (S:=Trace (BelowAt f u i) y) low b
    (fun x => trace_low s (p.row s c o i).low (.const _ _) x) (.refl _ _)
    (fun _ _ m e t => t.trans (.edge ⟨m,e⟩))

#print axioms Chains.payer
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
