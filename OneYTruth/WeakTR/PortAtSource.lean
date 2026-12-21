import OneYTruth.WeakTR.PortProjectStep

/-! Only a visible direct issuer can require a new isolated test. Its whole returned forest is good. -/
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

variable {width₀₀ width₀₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.noReal (p : Sealed t d r b w) : NoReal w := by
  obtain ⟨_,_,l,m,h⟩ := p
  rintro i y ⟨_,_,v⟩
  rcases h.part.mp v with q|q
  · exact l.noReal _ _ ⟨_,_,q⟩
  exact private_ne _ _ y (m.segment q.1).2.2.symm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Projection.issuer (pr : Projection J D scene g h top d p₀ f l₀ e p₁ f' l₁)
    (p : D i v) (base₀ : CommonRoot f w) (no : NoReal w)
    (n : ∀ j x, ¬Link f' j v x) (c : lookup f' v z) : z = w := by
  obtain ⟨_,q⟩ := pr.vis.word (pr.spine.ends p).1
  obtain rfl := (base₀.at_link q).resolve_right (fun ⟨_,r⟩ => pr.no_links p n _ _ r)
  obtain ⟨_,_,t⟩ := pr.vis.words.2 _ _ q
  exact moved_unique (pr.word p q c) (no.fixed t)

variable (bk : Directory s a J) (ba : mem b a) (width₀ : WordAt b d r b)
    (seal₀ : Sealed t d r b w) (length₀ : Word (zero A) b w)
    (ih : Accepted (Endorsed J) t d r b)
include bk ba width₀ seal₀ length₀ ih

theorem direct_issue (frm : Frame e p₁ f' l₁)
    (v₀ : lookup f' v w) (i : Tender (prior J d) d w j m y)
    (u₀ : Install p₁ f' l₁ v m y z) :
    Framed y ∧ ¬Bad (Test J d) y ∧ Detached p₁ f' l₁ v z y := by
  obtain ⟨kd,h⟩ := seal₀.entry width₀ length₀ ih i
  have db := width₀.2.2.1.chain width₀.2.2.2.1 width₀.1
  have kb := kd.chain db width₀.1
  have ka := kb.up (Rules.Book.dom bk) ba
  obtain ⟨⟨_,_,_,_,rfl,tm⟩,_⟩ := (bk.entry s ka).mp h
  exact ⟨⟨_,_,_,_,rfl,tm.2.2.1⟩,bk.safe s ka h (bk.prior s d) (fun _ _ _ p => p.2) d,
    u₀.detached s frm v₀ (seal₀.initial kd width₀.left) length₀ kb⟩

#print axioms direct_issue
#print axioms Projection.issuer

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
