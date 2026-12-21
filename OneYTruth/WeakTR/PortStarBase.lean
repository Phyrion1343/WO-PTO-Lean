import OneYTruth.WeakTR.PortFullIssue

/-! A surviving star segment begins just after a real position or after the first position. -/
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


def StarBase (w : Obj A) :=
  ∀ a b, mem (triple a b (star A)) w → a = tag₁ A ∨ ∃ x, Address w a x

def StarBases (f : Obj A) := ∀ i w, lookup f i w → StarBase w

def Based (z : Obj A) := ∃ d p f l, z = Diagram d p f l ∧ StarBases f

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Based.at_diagram : Based (Diagram d p₀ f l₀) ↔ StarBases f := by
  constructor
  · rintro ⟨_,_,_,_,eq,q⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
    exact q
  exact fun q => ⟨_,_,_,_,rfl,q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem StarBase.left (q : StarBase w) (t : Word (zero A) d w)
    (u : mem (triple a b (star A)) w) : mem (zero A) a := by
  rcases q a b u with rfl|⟨_,_,_,p⟩
  · exact z_one _
  exact (t.span p).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem StarBase.move (q : StarBase w) (t : Word (zero A) d w) (on₀ : OnLetters K w)
    (r : Transport D K w z) (single : Single D) (stays : Stays D w)
    (fixed : ∀ i j b, mem i j → mem (triple j b (star A)) w → D i i) : StarBase z := by
  intro a b h
  obtain ⟨i,j,x,m,p,l,y⟩ := r.spec.mp h
  have no : ∀ u, star A ≠ Addr u := Outside.ne (.inr (.inl rfl))
  rcases y with ⟨_,_,_,k,_⟩|⟨ne,eq₀⟩
  · exact (no _ k).elim
  subst x
  obtain ⟨k,_⟩ := stays _ _ _ m ne
  obtain rfl := single k p
  rcases q _ _ m with e|⟨x,c,e,v,n,w₁⟩
  · exact .inl e
  obtain ⟨_,h⟩ := on₀ _ _ _ v
  have d₀ := (t.limits v).2.2
  have d₁ := t.limits m
  have eq : i = e := by
    rcases w₁ with y|y
    · rcases SetTree.Build.compare _ _ (d₀.ord t.finish) (d₁.2.2.ord t.finish) with g|g|g
      · exact (no _ (t.unique ⟨_,_,m,y,.inl g⟩ ⟨_,_,v,(d₀.ord t.finish).1 _ y _ n,.inr rfl⟩)).elim
      · subst j
        exact (no _ (t.unique ⟨_,_,m,y,.inr rfl⟩ ⟨_,_,v,(d₀.ord t.finish).1 _ y _ n,.inr rfl⟩)).elim
      exact (no _ (t.unique ⟨_,_,m,d₁.2.1,.inr rfl⟩
        ⟨_,_,v,(d₁.2.2.ord t.finish).1 _ d₁.2.1 _ n,.inl g⟩)).elim
    exact y
  subst e
  exact .inr ⟨_,_,_,r.spec.mpr ⟨_,_,_,v,fixed _ _ _ n m,k,.inl ⟨_,_,rfl,rfl,h⟩⟩,n,.inr rfl⟩

theorem starBase_low (w₀ : Shown B Γ p) :
    Defined B Γ (fun τ => StarBase (p τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s (((h1.comp (m2.ground B)).pair (h2.pair (Expr.const _ (star A)))).mem (w₀.comp ((m1.trans m2).ground B))))
      (Defined.or (Defined.arithmetic s ((h1.comp (m2.ground B)).eq (Expr.const _ (tag₁ A))))
        (by
          refine exObj s ?_
          intro X3 C3 π3 m3 v3 h3
          exact (address_def s (w₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) h3)))))



#print axioms StarBase.move

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
