import OneYTruth.WeakTR.PortOrdinaryLetters

/-! A copied link either follows its original or takes a step into the preceding block, from which the old row leads back to the root. -/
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


theorem OrdinaryCopy.mirror (p : Image g k y v) (ok : k = zero A ∨ y ≠ x) :
    Mirror f W₀ h k y v := by
  obtain ⟨_,q⟩ := pay.tgt.word ((pay.map.pos.onto _).mpr ⟨_,p⟩)
  obtain ⟨_,r⟩ := pay.inp.all _ (pay.map.coordinates p).2.1
  have l := (pay.column s p q r).resolve_right (fun a => ok.elim
    (fun e => SetTree.irrefl _ (e ▸ a.2.1)) (fun n => n a.1))
  exact Copied.mirror ⟨_,_,r,q,l.2⟩ pay.src.words pay.tgt.words

theorem OrdinaryCopy.split (p : Image g k x v) (n : mem (zero A) k)
    (lt : Register.Later k' k) (cut : lookup t k m) : Split f W₀ h k' x u v m := by
  obtain ⟨_,q⟩ := pay.tgt.word ((pay.map.pos.onto _).mpr ⟨_,p⟩)
  obtain ⟨_,r⟩ := pay.inp.all _ pay.map.first
  obtain ⟨_,_,_,_,_,_,_,_,l,b,a,w,d,_,t,e,sp,_⟩ := (pay.column s p q r).resolve_left
    (fun v => SetTree.irrefl _ ((v.1.resolve_right (fun h => h rfl)) ▸ n))
  obtain rfl := before_eq l lt
  obtain rfl := pay.lst.2.2.2 b cut
  have st : Stitched f W₀ h _ x u v _ := ⟨_,_,_,_,_,r,w,q,a,pay.inp.fits _ _ r a _
    (pay.lst.at_index cut).2.1,t,sp⟩
  exact st.split pay.src.words pay.tgt.words w e (fun _ y => moved_word s d
    (image_low s _ _) (pay.map.single _)
    (pay.inp.defined pay.map (.inl ((pay.map.coordinates p).1.down pay.map.count lt.1))
      (.inr rfl) w) y)

theorem OrdinaryCopy.origins (p : Image h k y v) (l : Link W₀ i v w) :
    (∃ z, Link f i y z ∧ Image h k z w) ∨
    ∃ k' z, Image h k' z w ∧ Trace (Link f i) z y := by
  obtain ⟨n,m,_⟩ := (pay.map.eq _ _ _).mp p
  have rp := pay.steps s
  by_cases eq : y = x
  · subst y
    have same (e : Link f i x w) : ∃ z, Link f i x z ∧ Image h k z w :=
      ⟨_,e,pay.map.fixed n (pay.src.prior _ _ _ e).2⟩
    rcases rp.first _ n _ p with t|⟨k',m',_,mj,r⟩
    · exact .inl (same ((t _ _).mp l))
    rcases (r _ _).mp l with ⟨a,_,edge,h⟩|⟨_,e⟩
    · obtain ⟨_,b,_,tr⟩ := pay.src.chains.payer s pay.src.words pay.src.prior
        pay.map.ord pay.hit (edge.pos pay.src.words).1 (a.up rp.position mj)
      obtain rfl := pay.src.words.single _ edge b
      exact .inr ⟨_,_,h,tr.mono (fun _ _ l => l.2)⟩
    exact .inl (same e)
  exact .inl ((rp.same _ n _ _ m eq p _ _).mp l)

#print axioms OrdinaryCopy.origins

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
