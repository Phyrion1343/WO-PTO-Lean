import OneYTruth.WeakTR.PortColumnPaths

/-! Lifting the activation test, including its restrictions on all positions above the payment. -/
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

variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Columns D d f l₀ d' f' l₁)
include src raw col
variable (low : WRel D) (inj : ∀ i j v, D i v → D j v → i = j)
include low inj

theorem Columns.tight (p : D i v) (q : D x y) (t : Tight f' l₁ c y v) :
    Tight f l₀ c x i := by
  refine ⟨col.kind p t.1,?_⟩
  rintro n w j z r ⟨_,_,l⟩ b
  obtain ⟨_,h⟩ := raw.word (col.ends p).2
  obtain ⟨_,_,m⟩ := src.words.2 _ _ r
  obtain ⟨_,_,k⟩ := raw.words.2 _ _ h
  have sw := Transport.word (col.word p r h) m k.finite (unchanged m.finish)
    col.single (col.on src r)
  obtain ⟨_,g⟩ := sw.find (m.span l)
  obtain ⟨_,rfl,u⟩ := t.2 (fun e => n (inj _ _ _ (e ▸ p) q)) _ _ _ h g b
  obtain ⟨_,⟨_,a,d⟩,e⟩ := (col.links src raw p).mp ⟨_,h,g⟩
  obtain rfl := src.full.single r a
  exact ⟨_,m.unique ⟨_,_,l⟩ d,(col.cone s src raw low inj e q).mpr u⟩

theorem Columns.heats (q : D x y) (t : HeatOK f' l₁ c y) : HeatOK f l₀ c x := by
  constructor
  · intro i h
    have m : mem i d := by
      rcases h.1 with ⟨_,l⟩|⟨_,l⟩ <;> exact src.data.domain l
    obtain ⟨_,p⟩ := col.all _ m
    exact col.tight s src raw low inj p q (t.1 _ ((col.cone s src raw low inj p q).mp h))
  intro i j z k b l h
  obtain ⟨_,p⟩ := col.all _ (src.prior _ _ _ l).1
  obtain ⟨_,r⟩ := col.all _ (src.inside j _ _ (col.ends p).1 l)
  exact (col.cone s src raw low inj p q).mpr (t.2 _ _ _ ((col.ordinary src raw p).mp k)
    b ((col.links src raw p).mpr ⟨_,l,r⟩) ((col.cone s src raw low inj r q).mp h))

theorem Columns.firing (p : D u v) (q : D x y) (b : Bare d p₀ l₀ u)
    (t : Firing d' p₁ f' l₁ v y c) : Firing d p₀ f l₀ u x c := by
  have chip := (col.chip src raw p).mpr t.2.1.chip
  obtain ⟨_,_,k,_,_,z⟩ := src.chip (col.ends p).1 chip
  obtain ⟨_,h,r⟩ := (col.links src raw p).mp (t.payment raw)
  obtain rfl := inj _ _ _ r q
  obtain ⟨_,rfl⟩ := (z _ _).mp h
  obtain ⟨o,_,a,m⟩ := t.2.2.1
  exact ⟨b,k,⟨o,_,(col.size src raw q).mpr a,m⟩,col.heats s src raw low inj q t.2.2.2⟩

#print axioms Columns.firing

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
