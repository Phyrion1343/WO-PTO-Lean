import OneYTruth.WeakTR.PortRightBatch

/-! At a direct gate, charge the original host and every sibling the very same smaller rank. -/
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

theorem Board.bottom_batch (low : WRel D) (p : Filed J x' a (width ht₀ A M ι₀))
    (cut : D x x') (ex : Exposed d p₀ l₀ x m)
    (mv : Motion ht₀ M ι₀ ι₁ (zero A) (zero A) x' u' c)
    (l : mem m' m) (n : StringAt ht₀ M ι₀ K x' a u' m')
    (sm : AddressMap x d c b g e h) (lg : AddressMap x' u' c b' g' e' h')
    (mt : Matches ht₀ M ι₁ (Twin D g g') e p₁ W₀ l₁)
    (lab : SiblingData l₀ g x m e l₁) (rep : ∀ k v, Image h k x v → MarkAt l₁ v m') :
    Board (ht₀:=ht₀) M ι₁ K (Twin D g g') (Sent ht₀ M ι₀ (Refile J x' a u') g') e p₁ W₀ l₁ := by
  obtain ⟨_,_,_,_,q,r₀⟩ := bd.expose s low p
  have t : Le a u' := mv.fin.2 _ q.within
  have win : BlockMap D x d x' u' :=
    ⟨low,bd.mt.single,bd.mt.all,fun v _ => t.down lg.ord (r₀ _ _ v),fun v w => bd.mt.order v w,cut⟩
  obtain ⟨L',stk,one,same,sn⟩ := bd.peeled s low p cut ex mv.fin l n
  have trim : Trim D d = D := by
    funext i y
    exact propext ⟨And.right,fun h => ⟨(bd.mt.ends h).1,h⟩⟩
  have sh : Shipment ht₀ M ι₀ ι₁ K D (Refile J x' a u') L' l₁ x d x' u' c
      (zero A) (zero A) b g e h b' g' e' h' := by
    refine ⟨by rw [trim];exact stk,win,mv,.inl rfl,sm,lg,(bd.mt.ends cut).2.1,?_,?_,mt.frm.data.single⟩
    · rintro y j v (⟨rfl,_⟩|⟨_,k⟩) w
      · exact (SetTree.irrefl _ w).elim
      exact bd.safe_cut s low cut ex.2.2.2 k w
    intro i k y j v w
    by_cases eq : i = x
    · subst i
      obtain rfl := w.unique sn one
      exact rep _ _ (sm.origin s v)
    obtain ⟨_,z,old⟩ := bd.mt.frm.mark (sm.coordinates v).2.1
    obtain rfl := w.unique sn (same _ _ eq ⟨_,old⟩)
    exact ⟨_,((lab.at_tile s sm (sm.origin s v) bd.mt.frm.data.single old).resolve_right
      (fun t => eq t.1)).2⟩
  refine ⟨mt,sh.receive s ?_⟩
  intro i w
  by_cases eq : i = x
  · subst i
    exact ⟨_,one⟩
  obtain ⟨_,z⟩ := bd.mt.frm.mark w
  exact ⟨_,same _ _ eq z⟩

#print axioms Board.bottom_batch

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
