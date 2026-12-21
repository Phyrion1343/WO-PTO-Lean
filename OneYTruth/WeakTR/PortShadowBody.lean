import OneYTruth.WeakTR.PortShadowCharge

/-! At the first issuance the surviving address prefix points only at the old root. -/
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

/-- Starting a history on the outside of the two original ordinary children. -/
def FirstBody (J : Class₂ A) (lib base p f l u v y : Obj A) :=
  ∃ e q w t z, y = Diagram e q w t ∧ Le u e ∧ Preserved p f l u q w t ∧
    MirrorEnd lib base u v e q w t z ∧ J (tag₁ A) z

theorem ChosenIssue.firstBody (raw : Frame d p₀ f l₀)
    (tgt : Framed y) (tip : Bare d p₀ l₀ u) (edge : lookup p₀ u v)
    (look : lookup f u h) (word : Word (zero A) b h)
    (all : ∀ i, InPort i b → Address h i (zero A))
    (link : Link f j u (zero A)) (iss : ChosenIssue J base lib good p₀ f l₀ u j y) :
    FirstBody J lib base p₀ f l₀ u v y := by
  obtain ⟨_,a,_,_,is,_,new,sv,stars,cert,_,_,_,_,g,rfl,wrapped,entry⟩ := iss
  obtain ⟨_,_,_,_,_,_,cut,_⟩ := is
  obtain ⟨_,_,x⟩ := (Link.address raw.words look).mp link
  have n : Le a b := .inl ((word.span x).2.down word.finish cut.1)
  obtain ⟨e',p₃,F₁,l₃,r,p₄,W₂,l₄,L,rfl,eq,same,sf,att,lab,cop,root⟩ := new.state
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain ⟨_,_,_,_,_,eq,frm,orig,lock,_⟩ := sv.1
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  have ord := member_ord raw.tree.ord tip.1.1
  have rt := Grafted.of_full (Framed.unpack.mp tgt) same sf att lab frm.tree
    sv.1.rooted (frm.full.domain orig) ord
  have pos := (at_zero ord).resolve_left (fun h => SetTree.zero _ _ (h ▸ raw.tree.back tip.1.1 edge))
  have off := sf.away pos
  refine ⟨_,_,_,_,_,rfl,rt.bound,same,⟨_,_,_,_,L,rfl,wrapped.1.2.2.1,
    ⟨sf.low,sf.single,fun t => sf.into t,sf.total,fun p q => sf.lt p q,
      ?_,fun p q => rt.label p q,off,?_⟩,sf⟩,entry⟩
  · intro i v' z t
    rw [rt.parent t]
    exact or_congr (and_congr_right (fun _ => ⟨fun q => raw.tree.single q edge,
      fun e => e.symm ▸ edge⟩)) Iff.rfl
  intro i w x y t k z
  by_cases ix : i = zero A
  · subst i
    obtain ⟨_,sealed₀,len⟩ := (wrapped.2 _ _ _ orig k).resolve_right (fun h => h.1 rfl)
    have spl := root _ _ _ _ _ t orig lock.1 look z
    have l := cert.word.2.2.1
    have r := cert.word.2.2.2.1
    exact ⟨_,len,spl.ends s word lock.1 n r,
      Reflects.first_root cert.word.1 sealed₀ r (initial_names spl word lock n l all).1
        (Live.initial spl word lock n l all)⟩
  obtain ⟨_,a₀⟩ := frm.word (sf.into t).1
  exact (wrapped.nonroot s sv stars sf off cert.word.1 a₀ k ix (cop _ _ _ _ t ix a₀ z)).2

#print axioms ChosenIssue.firstBody
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
