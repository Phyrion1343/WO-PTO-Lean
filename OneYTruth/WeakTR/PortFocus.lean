import OneYTruth.WeakTR.PortFirstPay

/-! The shortest bad string at the actual first-row payment of §2.3. -/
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

def Framed (y : Obj A) := ∃ d p f l, y = Diagram d p f l ∧ Frame d p f l

theorem Frame.framed (o : Frame d p₀ f l₀) (v : Link f j u x)
    (r : Result p₀ f l₀ u x j t y) : Framed y := by
  obtain ⟨_,_,_,_,h,k,_⟩ := o.result s v r
  exact ⟨_,_,_,_,h,k⟩

theorem focus_first (c₀ : Frozen K J b scene top good lib) (k : WRel K)
    (o : Frame d p₀ f l₀) (r : Rooted (lookup p₀) d)
    (p : Link f (tag₁ A) u (zero A))
    (v : Result p₀ f l₀ u (zero A) (tag₁ A) t y) (bad : Bad K y)
    (c : mem f scene) (n : mem l₀ scene) :
    (∃ z, Erase p₀ f l₀ u z ∧ Bad K z) ∨
      ∃ h y h' z, Issued K (Result p₀ f l₀ u (zero A) (tag₁ A))
        f u (zero A) (tag₁ A) h y (zero A) h' z ∧
        Framed y ∧ Framed z ∧ mem z good ∧ Independent p₀ f l₀ u y z := by
  by_cases e : ∃ z, Erase p₀ f l₀ u z ∧ Bad K z
  · exact .inl e
  have m := (o.prior _ _ _ p).1
  have g := no_empty s (j:=tag₁ A) (x:=zero A) o.tree m
    (fun z q h => e ⟨z,q,h⟩)
  obtain ⟨a,l⟩ : ∃ a, ListAt f u (zero A) (tag₁ A) a t := by
    obtain ⟨_,_,_,_,_,l,_⟩ := v
    exact ⟨_,l⟩
  obtain ⟨a',h,y',w,b',h',q,t',bad',k',i,j',z',u',g'⟩ :=
    shortest s k (result_rel s _ _ _ _ _ _) ⟨_,_,l,v,bad⟩ g
  have data := o.input p q
  obtain ⟨z,bz,hz⟩ := (o.input p u').result s ((omega_ord _).1 _ o.size _ m)
    c₀.closed c₀.numbers c n (o.data.restrict o.tree.ord m) p₀
  have ng := g' z bz
  have reg := (c₀.states _).mpr ⟨hz,fun b => ng ((c₀.agrees _ hz).mpr b)⟩
  obtain rfl := i.one
  have t₀ : Issued K (Result p₀ f l₀ u (zero A) (tag₁ A))
      f u (zero A) (tag₁ A) h y' (zero A) h' z :=
    ⟨_,_,q,t',bad',k',i,j',z',u',bz,ng⟩
  have hy := o.framed s p t'
  have z₀ := o.framed s p bz
  exact .inr ⟨_,_,_,_,t₀,hy,z₀,reg,(t₀.installed s data o.tree r).first s o m z₀⟩

#print axioms focus_first
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
