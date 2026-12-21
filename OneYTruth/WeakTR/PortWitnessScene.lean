import OneYTruth.WeakTR.PortWitnessMove

/-! A closed scene containing the selected templates as well as the bad successors. -/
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

def AnswerChoice (J : Class₂ A) (a x v : Obj A) :=
  ∃ z y, v = pair z y ∧ WithAnswer J a x z y ∧ Bad (LockedPlay J a) z

def Choices (J : Class₂ A) (a scene : Obj A) :=
  ∀ x, mem x scene → Bad (LockedPlay J a) x →
    ∃ z y, mem z scene ∧ mem y scene ∧ WithAnswer J a x z y ∧ Bad (LockedPlay J a) z

theorem answerChoice_low (h : WRel J) (a : Obj A) : WRel (AnswerChoice J a) := by
  have k : WRel (LockedPlay J a) := RunMove.low s (J:=J) h _ _
  intro X Γ x v x₀ v₀
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((v₀.comp ((m1.trans m2).ground B)).eq ((h1.comp (m2.ground B)).pair h2)))
      (Defined.and (withAnswer_low s (J:=J) h (Expr.const _ a) (x₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
      (Bad.wide s (J:=LockedPlay J a) k (h1.comp (m2.ground B))))))

theorem freeze_answers (h : WRel J) (a seed : Obj A) :
    ∃ b, SetTree.Closed b ∧ mem seed b ∧ Choices J a b ∧
      ∀ x, mem x b → (Bad (LockedPlay J a) x ↔ Bad (within (LockedPlay J a) b) x) := by
  obtain ⟨b,c,t,j⟩ := hull s (J:=AnswerChoice J a) (answerChoice_low s (J:=J) h a) seed
  have w : Choices J a b := by
    intro x m r
    obtain ⟨z,k,d⟩ := r.move s
    obtain ⟨y,v⟩ := LockedPlay.answer k
    obtain ⟨_,u,z',y',rfl,e,g⟩ := j x m ⟨_,z,y,rfl,v,d⟩
    exact ⟨z',y',(parts c u).1,(parts c u).2,e,g⟩
  have d : WRel (LockedPlay J a) := RunMove.low s (J:=J) h _ _
  refine ⟨b,c,t,w,fun x m => ⟨fun u => ?_,fun z => z.mono (fun _ _ e => e.2.2)⟩⟩
  let P (x : Obj A) := mem x b ∧ Bad (LockedPlay J a) x
  have p : Wide P := fun l => (Defined.arithmetic s (l.mem (.const _ _))).and (Bad.wide s (J:=(LockedPlay J a)) d l)
  have e : WRel (within (LockedPlay J a) b) := fun l m => (Defined.arithmetic s (l.mem (.const _ _))).and
    ((Defined.arithmetic s (m.mem (.const _ _))).and (d l m))
  refine bad_of_persists s (J:=within (LockedPlay J a) b) (S:=P) e p ?_ ⟨m,u⟩
  rintro z ⟨l,r⟩
  obtain ⟨y,_,t,_,q,v⟩ := w _ l r
  exact ⟨y,⟨l,t,q.forget⟩,t,v⟩

theorem close_answers (d p : Obj A) (h : WRel J) :
    ∃ b z good lib, mem p b ∧ Choices J d b ∧ Frozen (LockedPlay J d) J d b z good lib := by
  have k : WRel (LockedPlay J d) := RunMove.low s (J:=J) h _ _
  obtain ⟨b,c,t,w₀,f⟩ := freeze_answers s (J:=J) h d (pair p (pair d (omega A)))
  obtain ⟨v,w⟩ := parts c t
  obtain ⟨l,o⟩ := parts c w
  obtain ⟨z,a,e,r⟩ := height s c
  obtain ⟨good,g⟩ := Wide.separate s (P:=fun x => ¬Bad (LockedPlay J d) x)
    (fun u => (Bad.wide s (J:=LockedPlay J d) k u).neg) b
  let E (i x : Obj A) := InPort i d ∧ J i x
  have u : WRel E := by
    intro X Γ i x m n
    exact ((Defined.arithmetic s ((Expr.const _ (num A A.raw.zero)).mem m)).and
      ((Defined.arithmetic s (m.mem (.const _ d))).or
        (Defined.arithmetic s (m.eq (.const _ d))))).and (h m n)
  obtain ⟨lib,j⟩ := table s (J:=E) u b b
  refine ⟨b,z,good,lib,v,w₀,c,o,l,a,e,r,f,fun x => (g x).trans ?_,fun i x => (j i x).trans ?_⟩
  · exact and_congr_right fun m => not_congr (f x m)
  constructor
  · exact fun ⟨_,m,q,t⟩ => ⟨q,m,t⟩
  rintro ⟨⟨u,h⟩,q,n⟩
  exact ⟨h.elim (fun t => c.trans _ l _ t) (fun t => t.symm ▸ l),q,⟨u,h⟩,n⟩

#print axioms close_answers
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
