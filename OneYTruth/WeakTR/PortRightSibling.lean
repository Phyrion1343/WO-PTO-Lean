import OneYTruth.WeakTR.PortRightBrother

/-! Match a real bottom cut with any admissible lowering of the visible tail labels. -/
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
variable (rep : Repetition ht₀ M ι₀ ι₁ D d p₀ f l₀ x x' u' c b g e h b' g' e' h')
include rep

variable (ex : Exposed d p₀ l₀ x m)
    (ed : SiblingEdges p₀ g h p₂) (wd : SiblingWords f g h e W₀) (lab : SiblingData l₀ g x m e l₂)
include ex ed wd lab

theorem Repetition.rows (p : Twin D g g' v w) :
    ReadColumn ht₀ M ι₁ (Twin D g g') W₀ l₂ v w := by
  obtain ⟨k,i,j,p,q,d₀⟩ := p
  have r := rep.sm.origin s p
  have a := rep.actual s q
  obtain ⟨l,n,_⟩ := rep.lg.coordinates q
  have rp := sibling_replica s rep.src.frm ex rep.sm wd lab ed l
  obtain ⟨_,_,_,_,u,b,t,h₀,tag,rows⟩ := rep.src.rows d₀
  obtain ⟨_,u',b',tr⟩ := wd.change s rep.src.frm rep.sm r u b
  refine ⟨_,_,_,_,u',b',t,rep.mv.ordinary_stats a l n h₀,?_,?_⟩
  · exact tag.imp (fun p => ⟨p.1.imp (rp.kind r) (rp.kind r),p.2⟩)
      (fun p => ⟨Or.imp (rp.kind r) (rp.kind r) p.1,p.2⟩)
  intro i₀ y pos
  by_cases y₀ : ∃ i, y = Addr i
  · obtain ⟨i₁,rfl⟩ := y₀
    obtain ⟨_,e,g₀⟩ := (rp.mirror r).mp (show Link W₀ i₀ v i₁ from ⟨_,u',pos⟩)
    obtain ⟨_,z₀,z₁⟩ := rep.src.at_real d₀ e
    obtain ⟨_,z₂,z₃⟩ := rep.new_leg s z₀ g₀ l ((rep.sm.eq _ _ _).mp g₀).2.1
    exact .inr ⟨_,_,rfl,z₂,rep.mv.ordinary_leg a z₃ l n (.inr (.inl (zero_le_leg z₁))) z₁⟩
  obtain ⟨_,_,g₀⟩ := pos
  obtain ⟨_,_,_,d,rfl,rfl,⟨_,_,_,e,_⟩|⟨_,rfl⟩⟩ := tr.spec.mp g₀.1
  · exact (y₀ ⟨_,e⟩).elim
  rcases rows _ _ ⟨_,_,d,g₀.2⟩ with ⟨e₀,e₁,e₂,h₁⟩|⟨_,_,e,_⟩
  · exact .inl ⟨e₀,e₁,e₂,rep.mv.ordinary_leg a (rep.base_copy l) l n
      (.inr (.inl (zero_le_leg h₁))) h₁⟩
  exact (y₀ ⟨_,e⟩).elim

theorem Repetition.split :
    RightMove (Diagram d p₀ f l₀) (Diagram e p₂ W₀ l₂) ∧
    Matches ht₀ M ι₁ (Twin D g g') e p₂ W₀ l₂ := by
  have frm := sibling_frame s rep.src.frm ex rep.sm wd lab ed
  exact ⟨⟨Framed.unpack.mpr frm,_,_,_,_,rfl,rep.src.frm,
      .inl ⟨_,_,_,fun a => (tag₁₂ A a.1.symm).elim,ex,_,_,_,_,_,_,_,rfl,
        (packed_iff s).mpr rep.sm,ed,wd,lab⟩⟩,
    frm,Twin.single rep.sm rep.lg rep.win,fun p => rep.ends s p,
    Twin.all rep.sm rep.lg rep.win,fun h k => Twin.lt rep.sm rep.lg rep.win h k,
    fun q => rep.bottom s ed q,fun q => rep.rows s ex ed wd lab q⟩
#print axioms Repetition.split

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
