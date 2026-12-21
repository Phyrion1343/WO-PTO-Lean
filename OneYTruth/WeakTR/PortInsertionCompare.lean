import OneYTruth.WeakTR.PortInsertionAudience

/-! Both copies of an installed word have the same length, private segments and corresponding addresses. -/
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

theorem Insertion.compare (p : Offset g' i j) (q : Offset g i y)
    (a : lookup W₁ j w) (b : lookup W₀ y t) :
    (∃ c, Word (zero A) c w ∧ Word (zero A) c t) ∧ SameTail w t ∧
      ∀ n, SameAddress (AppendMap D v g' g) n w t := by
  have sp := ins.spine s sh dv at₀
  obtain ⟨_,l,r₀⟩ := sh.bind s p a
  obtain ⟨_,n,r₁⟩ := ins.bind s q b
  obtain rfl := ins.tpl.2.2.1.full.single l n
  obtain ⟨_,_,len⟩ := ins.tpl.2.2.1.words.2 _ _ l
  obtain ⟨_,wl,ll⟩ := sh.size
  obtain ⟨_,wr,lr⟩ := ins.size
  have host : SameAddress (AppendMap D v g' g) m h' h := by
    intro z k x
    rw [dv.hosts at₀ call₀ ins.look sh.look ob available z k x]
    constructor
    · rintro ⟨y,t,u⟩
      have e := (ins.src.prior _ _ _ (show Link f z _ _ from ⟨_,ins.look,t⟩)).2
      exact ⟨_,t,.inl ⟨(dv.audience.spine.lt u at₀).mpr e,u⟩⟩
    rintro ⟨y,t,⟨_,u⟩|⟨_,_,u⟩⟩
    · exact ⟨_,t,u⟩
    exact ((offset_suffix s ins.sc).lower u
      (ins.src.prior _ _ _ (show Link f z _ _ from ⟨_,ins.look,t⟩)).2).elim
  obtain ⟨l,r,w,t⟩ := bind_portion s (offset_suffix s sh.sc) (offset_suffix s ins.sc)
    (D:=AppendMap D v g' g) (fun _ _ _ a b => .inr ⟨_,a,b⟩) len
    (graft_defined sh.tpl sh.sc l) (graft_defined ins.tpl ins.sc l)
    (fun a b => sp.inj (sh.tables s).tree.ord a b)
    (dv.tail at₀ call₀ ins.look sh.look) host wl wr ll lr r₀ r₁
  exact ⟨⟨_,l,r⟩,w,t⟩

#print axioms Insertion.compare

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
