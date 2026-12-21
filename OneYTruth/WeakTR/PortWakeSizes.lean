import OneYTruth.WeakTR.PortWakeLinks

/-! A newly blue owner has exactly its stretched length, including at a limit. -/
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


variable (wk : Woken k₀ d p₀ f l₀ u h bound e c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂)
include wk

variable (raw : Frame d₀ p₃ W₂ l₃) (nap : Rest d₀ p₃ W₂ l₃ x k₀ z)
    (sc : SumScale x (slot A (length k₀)) g' d₀)
include raw nap sc

variable (dv : Display op cost k₀ D b bound Θ₀ cap d₀ p₃ W₂ l₃ homes reds tickets d p₀ f l₀)
    (at₀ : D u x) (red : mem x reds) (last₀ : Register.Later z d₀)
    (chg : Awaken reds x reds') (sz : SizeAt W₂ x a) (co : Coord b tickets x a e)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
omit raw
include dv at₀

include red last₀ chg sz co bank₀
variable (positive : mem (zero A) b)
include positive
theorem Woken.sizes : RowSizes (AppendMap D u g g') b bound homes reds' tickets W₂ l₃ f' l₂ := by
  intro i v t q
  rcases wk.locate s nap sc dv at₀ last₀ t q with ⟨l,r,m⟩|⟨a₀,b₀⟩
  · have tr := wk.old_part s
    have keep : Stay u i i := ⟨l,rfl⟩
    obtain ⟨rr,bl,ff⟩ := dv.sizes r q
    refine ⟨fun n => ?_,fun n => ?_,fun n => ?_⟩
    · obtain ⟨a,b⟩ := rr ((chg _).mp n).1
      exact ⟨tr.kind keep a,tr.size keep b⟩
    · obtain ⟨a,b⟩ := bl ⟨n.1,fun h => n.2 ((chg _).mpr
        ⟨h,fun e₀ => SetTree.irrefl _ (e₀ ▸ m)⟩)⟩
      exact ⟨tr.kind keep a,fun _ _ p h => tr.size keep (b _ _ p h)⟩
    exact ⟨fun _ h => tr.kind keep ((ff n).1 _ h),fun _ h => tr.size keep ((ff n).2 _ h)⟩
  subst i v
  have k := dv.rows.1 _ red
  refine ⟨fun n => (((chg _).mp n).2 rfl).elim,fun _ => ⟨wk.normal,?_⟩,
    fun n => (n k).elim⟩
  intro m r q h₀
  obtain rfl := sz.unique dv.raw.words q
  have here : HasPlace W₂ a x := by
    have p := (dv.rows.2.1 _ k).2.1.length_le dv.raw.words sz
    have o : IsOrd a := by obtain ⟨_,_,r⟩ := sz; exact r.finish
    exact SizeAt.place sz ⟨p.down o positive,.inr rfl⟩
  obtain rfl := dv.bill.1.single k here bank₀.base co h₀
  obtain ⟨_,r⟩ := ((wk.tables s).full.2 _ wk.at_root).exists
  exact ⟨_,r,(wk.kept s r).1⟩

#print axioms Woken.sizes

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
