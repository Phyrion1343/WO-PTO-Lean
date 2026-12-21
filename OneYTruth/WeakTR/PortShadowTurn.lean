import OneYTruth.WeakTR.PortStaticKeep

/-! Projection of every selected physical step to an actual static step. -/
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

variable {arity hist : Obj A}
variable (pr : Shadow lib base (Test J (tag₁ A)) D hist g h top d p₀ f l₀ e p₁ f' l₁)
    (book : Register.Ledger (Test J (tag₁ A)) K hist b g t top h c)
    (hs : Histories J (Test J (tag₁ A)) lib base scene hist)
    (fr : Frozen (LockedPlay J base) J base scene top good key)
    (bk : Directory s a J) (ba : mem base a) (one : mem (tag₁ A) a)
    (tab : Archive base good key lib) (calm : Calm f l₀)
    (marks : MarkedBy e l₁ top) (rooted : Rooted (lookup p₁) e)
    (tgt : Framed y) (inside : mem y scene) (lab : Labelled y)
include pr book hs fr bk ba one tab calm marks rooted tgt inside lab

theorem Shadow.turn (q : Selected J base lib good scene e p₁ f' l₁ y) :
    ∃ z, Shadowed lib base (Test J (tag₁ A)) hist g h top y z ∧
      StaticMove (Diagram d p₀ f l₀) z := by
  have ord₀ := member_ord (Rules.Book.dom bk) ba
  rcases q with ⟨x,m,n,lock,b⟩|⟨v,tip,ne,act⟩
  · rcases pr.cover _ (b.1.inside pr.raw) with ⟨i,c⟩|⟨i,k⟩
    · obtain ⟨_,_,p,h,r⟩ := pr.divide s book c hs.closed hs.numbers marks
        (fun e => lock ⟨rfl,e⟩) b
      exact ⟨_,p,StaticMove.unpack.mpr ⟨h,pr.vis,
        .inl ⟨_,_,_,fun e => lock ⟨rfl,(pr.root c).mp e⟩,r⟩⟩⟩
    exact pr.hidden_split s book hs fr tgt inside lab marks.2.1 k b
  rcases pr.cover _ tip.1.1 with ⟨i,c⟩|⟨i,k⟩
  · have neq := mt (pr.root c).mp ne
    have b := pr.bare s c tip
    obtain ⟨_,l⟩ := pr.raw.word tip.1.1
    obtain ⟨_,_,w⟩ := pr.raw.words.2 _ _ l
    have only := pr.visible_word calm c l ne
    rcases act with r|⟨_,_,_,_,_,li,n,_⟩|⟨_,_,fire,_⟩|⟨_,m,_,r⟩|
      ⟨_,_,_,_,k,_,_,paid,_⟩|⟨j,_,li,_,q⟩
    · obtain ⟨_,t,h,p⟩ := pr.delete s c tip r
      exact ⟨_,p,StaticMove.unpack.mpr ⟨h,pr.vis,.inr ⟨_,b,neq,.inl t⟩⟩⟩
    · exact (n (only.only ((Link.address pr.raw.words l).mp li))).elim
    · have z := only.only ((Link.address pr.raw.words l).mp (fire.payment pr.raw))
      exact (pr.root_solid calm (z ▸ fire.owner)).elim
    · obtain ⟨_,t,h,p⟩ := pr.delta s c tip r
      exact ⟨_,p,StaticMove.unpack.mpr ⟨h,pr.vis,.inr ⟨_,b,neq,.inr ⟨m,t⟩⟩⟩⟩
    · exact ((pr.visible_word calm c k ne).no_tender paid).elim
    obtain ⟨_,edge⟩ := rooted _ tip.1.1 ne
    exact pr.issued s book hs bk one tgt inside marks.2.1 c tip edge
      (q.firstBody s pr.raw tgt tip edge l w (only.full w) li)
  exact pr.hidden_turn s book hs fr tgt inside lab marks.2.1 ord₀ tab (pr.root_solid calm)
    k tip act

#print axioms Shadow.turn
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
