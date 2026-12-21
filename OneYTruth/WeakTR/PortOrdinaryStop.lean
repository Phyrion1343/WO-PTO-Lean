import OneYTruth.WeakTR.PortOrdinaryCopy

/-! Each low chain still ends at an occupied non-real position. At the root the chain may continue in an earlier copy. -/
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

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay


theorem OrdinaryCopy.root_stop (p : Image h k x v) (l : HasPlace f i x)
    (a : Halt f i x) : LowStop W₀ i v := by
  let Q (k : Obj A) := Le k c → ∀ v, Image h k x v → LowStop W₀ i v
  have wide : Wide Q := by
    intro X Γ k h₀
    refine (le_def s h₀ (.const _ _)).imp (allObj s ?_)
    intro Y Δ π m v z
    exact (Defined.arithmetic s ((Expr.const _ h).entry
      ((h₀.comp (m.ground B)).pair (.const _ x)) z)).imp (lowStop_low s (.const _ _) (.const _ _) z)
  have o := l.ord pay.src.words
  have g := l.pos pay.src.words
  have rp := pay.steps s
  have all : ∀ k, Q k := by
    refine Wide.induct s (P:=Q) wide ?_
    intro k ih n v r
    have done (u : Halt W₀ i v) : LowStop W₀ i v :=
      ⟨_,.refl _ _,u,(pay.places s r).mpr l⟩
    rcases rp.first _ n _ r with e|⟨k',m,next,lt,b⟩
    · exact done (fun z t => a z ((e _ _).mp t))
    rcases SetTree.Build.compare _ _ (member_ord rp.position lt) o with l'|l'
    · exact done (fun z t => a z (((b _ _).mp t).resolve_left (fun h =>
        opposite (member_ord rp.position lt) h.1 l')).2)
    have q : Le i m := l'.symm.imp id Eq.symm
    have n' : Le k' c := .inl (n.down pay.map.count next.1)
    obtain ⟨_,e,h,t⟩ := pay.src.chains.payer s pay.src.words pay.src.prior pay.map.ord
      pay.hit g (q.up rp.position lt)
    obtain ⟨_,c₀⟩ := pay.map.full n' h
    obtain ⟨_,w₀⟩ := pay.map.full n' pay.map.first
    obtain ⟨_,rest,halt,place⟩ := ih _ next.1 n' _ w₀
    have tr := (rp.bridges s g o).chain s n' h t c₀ w₀
      ((b _ _).mpr (.inl ⟨q,_,e,c₀⟩))
    exact ⟨_,tr.trans rest,halt,place⟩
  exact all _ ((pay.map.eq _ _ _).mp p).1 _ p

theorem OrdinaryCopy.stop (p : Image h k y v) (l : LowStop f i y) : LowStop W₀ i v := by
  obtain ⟨z,tr,no,pl⟩ := l
  obtain ⟨n,m,_⟩ := (pay.map.eq _ _ _).mp p
  have low : Internal (Link f i) u :=
    fun _ _ a b => pay.map.ord.1 _ a _ (pay.src.prior _ _ _ b).2
  have nz := tr.inside m low
  obtain ⟨_,q⟩ := pay.map.full n nz
  have place : HasPlace f i y := by
    rcases tr.first s low m (link_low s _ _) with rfl|⟨_,⟨_,e,t⟩,_⟩
    · exact pl
    exact ⟨_,_,e,t⟩
  have path := pay.row_path s p q place tr
  by_cases eq : z = x
  · subst z
    obtain ⟨_,rest,halt,pl⟩ := pay.root_stop s q pl no
    exact ⟨_,path.trans rest,halt,pl⟩
  refine ⟨_,path,?_,(pay.places s q).mpr pl⟩
  intro w l
  obtain ⟨_,e,_⟩ := ((pay.steps s).same _ n _ _ nz eq q _ _).mp l
  exact no _ e

#print axioms OrdinaryCopy.stop

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
