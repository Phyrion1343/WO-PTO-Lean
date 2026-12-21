import OneYTruth.WeakTR.PortRightDistinct

/-! A visible endpoint has no marked ancestor. A terminal string exposes precisely one host. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.clean (low : WRel D) (p : D u v) (last : Register.Later v (width ht₀ A M ι₀)) :
    Bare d p₀ l₀ u := by
  have n := (bd.mt.ends p).1
  refine ⟨⟨n,?_⟩,?_⟩
  · intro i h
    obtain ⟨_,q⟩ := bd.mt.all _ h
    exact (last.2 _ (bd.mt.ends q).2.2).imp (bd.mt.order q p).mpr (fun t => bd.mt.inj (t ▸ q) p)
  intro i t
  have l := t.inside n bd.mt.frm.tree.inside
  obtain ⟨x,q⟩ := bd.mt.all _ l
  obtain ⟨_,f⟩ := bd.mt.frm.mark l
  refine bd.stock.clear q f ?_
  intro a e k
  obtain ⟨_,_,_,_,r,_⟩ := bd.stock.ticket k
  have g := bd.mt.before s low p r (.inl (bd.mt.over_base q)) ((bd.mt.ground_iff s low q p).mp t)
  exact opposite (bd.mt.visible p) (last.2 _ r.within) g

theorem Board.expose (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀)) :
    ∃ i m, D i x ∧ Exposed d p₀ l₀ i m ∧ Receipt ht₀ M ι₀ K x a (width ht₀ A M ι₀) m ∧
      ∀ i y, D i y → mem y a := by
  obtain ⟨i,m,v,t,h,_⟩ := bd.stock.ticket p
  have n := (bd.mt.ends v).1
  have ord := bd.mt.frm.tree.ord
  have z : mem (zero A) d := by
    rcases at_zero (member_ord ord n) with rfl|r
    · exact n
    exact ord.1 _ n _ r
  obtain ⟨u,last⟩ := precedes bd.mt.frm.size z
  obtain ⟨y,w⟩ := bd.mt.all _ last.1
  have b := bd.mt.over_base v
  refine ⟨i,m,v,⟨⟨u,last,?_⟩,t,h.cost.2,?_⟩,h,
    fun _ _ l => bd.mt.avoids s low l h (.inl b) (bd.mt.ends l).2.2⟩
  · rcases last.2 _ n with r|rfl
    · exact (bd.mt.ground_iff s low v w).mpr (h.span ((bd.mt.order v w).mp r) (bd.mt.ends w).2.2)
    exact .refl _ _
  intro j tr ne
  have r := tr.inside n bd.mt.frm.tree.inside
  obtain ⟨y,q⟩ := bd.mt.all _ r
  obtain ⟨_,g⟩ := bd.mt.frm.mark r
  refine bd.stock.clear q g ?_
  intro b e k
  obtain ⟨_,_,_,_,w,_⟩ := bd.stock.ticket k
  have o := (bd.mt.ground_iff s low q v).mp tr
  have l := bd.mt.before s low v w (.inl (bd.mt.over_base q)) o
  have le := bd.last_mark s low p k (fun c => ne (bd.mt.inj q (c ▸ v)))
  have q₁ := le.down h.begin_ord w.bounds.2.1
  exact SetTree.irrefl _ (w.fence ((o.le ht₀ (bd.mt.ends v).2.2).resolve_right
    (fun c => ne (bd.mt.inj (c ▸ q) v))) l h.within (h.span h.bounds.1 h.bounds.2.1)
    |> fun r => h.begin_ord.1 _ q₁ _ r)

#print axioms Board.expose

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
