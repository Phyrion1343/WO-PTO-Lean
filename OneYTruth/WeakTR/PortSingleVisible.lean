import OneYTruth.WeakTR.PortSingleTip

/-! A visible last column pays for its physical successor, including the reset at the base. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.zero_turn (low : WRel D) (tab : WRel J)
    (last : D u u') (tip : Register.Later u' (width ht₀ A M ι₀))
    (root : D (zero A) (slot A 3)) (ne : u ≠ zero A)
    (st : B.test (stepIndex M) ι₀ ι₁) (z : count ht₀ A M ι₁ = zero A) :
    Follows ht₀ M ι₁ K (Diagram d p₀ f l₀) := by
  have br := bd.clean s low last tip
  have size : width ht₀ A M ι₁ = u' := by
    have step (a r x) (p : Payment M ι₀ a r x) :=
      (show Motion ht₀ M ι₀ ι₁ a r x u' (count ht₀ A M ι₁) from ⟨st,tip,p,rfl⟩).extent.2.2 z
    rcases bd.mt.cut s last tip br root ne with ⟨_,_,_,_,_,p⟩|⟨_,_,_,_,_,_,_,_,_,p⟩|⟨_,_,p⟩ <;> exact step _ _ _ p
  have fr := frozen_size ht₀ st tip
  obtain ⟨_,step,⟨_,_,_,rfl,_,_,lab⟩,_,_,_,_,eq,tgt⟩ := bd.mt.erase s last fr br ne
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  refine ⟨_,step,_,_,_,_,_,_,trim_low s low _,tab,rfl,tgt,?_⟩
  rw [size]
  apply (bd.prune s low last tip).kept fr
  intro i x m p
  exact ⟨fun ⟨_,h⟩ => ⟨_,lab.get.mpr ⟨p.1,h⟩⟩,
    fun ⟨_,h⟩ => ⟨_,(lab.get.mp h).2⟩⟩

theorem Board.regular_turn (low : WRel D) (tab : WRel J)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (last : D u u') (tip : Register.Later u' (width ht₀ A M ι₀))
    (root : D (zero A) (slot A 3)) (ne : u ≠ zero A)
    (st : B.test (stepIndex M) ι₀ ι₁) (pos : mem (zero A) (count ht₀ A M ι₁)) :
    Follows ht₀ M ι₁ K (Diagram d p₀ f l₀) ∨
    (Ordinary l₀ u ∧ Link f (tag₁ A) u (zero A) ∧ Payment M ι₀ (zero A) (tag₁ A) (slot A 3)) := by
  have br := bd.clean s low last tip
  rcases bd.mt.cut s last tip br root ne with ⟨i,y,n,q,b,p⟩|⟨i,y,n,_,q,k,cut,b,l,p⟩|z
  · have mv : Motion ht₀ M ι₀ ι₁ (tag₁ A) (zero A) y u' (count ht₀ A M ι₁) :=
      ⟨st,tip,p,rfl⟩
    obtain ⟨_,_,_,step,mt,_,_,_,_,_,_,sm,lg,_,_,_,rfl,lab⟩ :=
      bd.mt.fired s low cl nums last q ne b mv pos
    obtain ⟨_,_,_,stats,pos₀⟩ := (show ∃ a, Register.Later a n ∧ Rising ht₀ M ι₀ ι₁ a y u' (count ht₀ A M ι₁) from by
      obtain ⟨o,_,sz,l⟩ := b.2.2.1
      obtain ⟨_,s₁,⟨_,rfl⟩|⟨tag,_⟩⟩ := bd.mt.tip q sz
      · obtain ⟨_,v₁,h₁⟩ := (bd.mt.frm.points _ (bd.mt.ends q).1).positive
        exact ⟨_,l,mv,s₁,(sz.unique bd.mt.frm.words v₁).symm ▸ h₁⟩
      exact (b.root.1.off_chip bd.mt.frm.data.single tag rfl).elim)
    have reg : RegularCut ht₀ M ι₀ (tag₁ A) (zero A) y :=
      .inr ⟨rfl,rfl,_,_,stats,pos₀⟩
    have r := bd.batch s low q last (bd.mt.frm.path _ _ _ (b.payment bd.mt.frm)) mv reg sm lg mt lab
    exact .inl ⟨_,step,_,_,_,_,_,_,twin_low s low _ _,sent_low s ht₀ _ _ tab _,rfl,r⟩
  · have mv : Motion ht₀ M ι₀ ι₁ (zero A) n y u' (count ht₀ A M ι₁) :=
      ⟨st,tip,p,rfl⟩
    obtain ⟨_,_,_,step,mt,_,_,_,_,_,_,sm,lg,_,_,_,rfl,lab⟩ :=
      bd.mt.paid s low cl nums last q br ne k cut l b mv pos
    have r := bd.batch s low q last (bd.mt.frm.path _ _ _ b) mv (.inl rfl) sm lg mt lab
    exact .inl ⟨_,step,_,_,_,_,_,_,twin_low s low _ _,sent_low s ht₀ _ _ tab _,rfl,r⟩
  exact .inr z

theorem Board.reset_turn (low : WRel D) (tab : WRel J) (book : Ledger ht₀ M t K)
    (last : D u u') (tip : Register.Later u' (width ht₀ A M ι₀))
    (step : Cheapest ht₀ A M ι₀ ι₁) (pos : mem (zero A) (count ht₀ A M ι₁))
    (base : Stats ht₀ A M ι₀ (slot A 3) (tag₁ A) (tag₁ A))
    (ne : u ≠ zero A) (ord : Ordinary l₀ u) (hit : Link f (tag₁ A) u (zero A))
    (g : Payment M ι₀ (zero A) (tag₁ A) (slot A 3)) :
    Follows ht₀ M ι₁ K (Diagram d p₀ f l₀) := by
  have br := bd.clean s low last tip
  by_cases k : ∃ i, lookup p₀ u i
  · obtain ⟨i,ed⟩ := k
    obtain ⟨_,h⟩ := bd.mt.all _ (bd.mt.frm.tree.inside _ _ br.1.1 ed)
    have leg := (bd.mt.bottom last).mpr (.inr ⟨_,ed,h⟩)
    obtain ⟨_,rec₀⟩ := step.receipt s book pos tip g base leg
    have fr := frozen_size ht₀ step.1.1 tip
    obtain ⟨_,mv,⟨_,_,_,rfl,_,_,lab⟩,_,_,_,_,eq,tgt⟩ := bd.mt.delta s last fr br ne ord hit rec₀.cost.1
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
    exact ⟨_,mv,_,_,_,_,_,_,trim_low s low _,refile_low s tab _ _ _,rfl,tgt,
      bd.install s low last fr ed h lab tgt.frm rec₀⟩
  have path := bd.mt.frm.path _ _ _ hit
  exact ((path.first s bd.mt.frm.tree.inside br.1.1 bd.mt.frm.tree.low).elim ne
    (fun ⟨_,p,_⟩ => k ⟨_,p⟩)).elim

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
