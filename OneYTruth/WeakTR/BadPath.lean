import OneYTruth.WeakTR.WalkLimits

/-! Bad paths in arbitrary definable games on countable objects. The path quantifier is implemented by a single real quantifier. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

def Path (J : Class₂ A) (x : Obj A) (F : N → Obj A) :=
  Indexed F ∧ F A.raw.zero = x ∧ ∀ i, J (F i) (F (A.raw.S i))

def Bad (J : Class₂ A) (x : Obj A) := ∃ F, Path J x F

def Witness (J : Class₂ A) (x : Obj A) (U : R) :=
  names A U A.raw.zero x ∧
    ∀ i, ∃ j, A.raw.S i = j ∧ ∃ y z, names A U i y ∧ names A U j z ∧ J y z

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem witness : Bad J x ↔ ∃ U, Witness J x U := by
  constructor
  · rintro ⟨F,⟨U,u⟩,rfl,k⟩
    exact ⟨U,u _,fun i => ⟨_,rfl,_,_,u _,u _,k i⟩⟩
  rintro ⟨U,p,k⟩
  have a (i) : ∃ y, names A U i y := by
    obtain ⟨j,_,y,_,a,_⟩ := k i
    exact ⟨y,a⟩
  choose F t using a
  refine ⟨F,⟨U,t⟩,names.single (t _) p,fun i => ?_⟩
  obtain ⟨_,rfl,y,z,a,b,j⟩ := k i
  rw [names.single (t _) a,names.single (t _) b]
  exact j

theorem witness_def (d : Family B Γ H) (x : Shown B Γ p) (a : Term Γ.real u) :
    Defined B Γ (fun k => Witness (H k) (p k) (u k)) := by
  refine (names_def s a (Term.const _) x).and (Defined.allN ?_)
  intro Y Δ π m i b
  refine Defined.exN ?_
  intro Z Θ ρ n j c
  refine (Defined.arithmetic s (SetTree.Def.succ A (n.num b) c)).and (exObj s ?_)
  intro T Ξ σ o y v
  refine exObj s ?_
  intro W Φ τ k z l
  let r := o.trans k
  let t := (m.trans n).trans r
  let w := v.comp (k.ground B)
  exact (names_def s (t.real a) ((n.trans r).num b) w).and
    ((names_def s (t.real a) (r.num c) l).and (d t w l))

theorem bad_def (d : Family B Γ H) (a : Shown B Γ p) :
    Defined B Γ (fun k => Bad (H k) (p k)) := by
  have b : Defined B Γ (fun k => ∃ U, Witness (H k) (p k) U) := by
    refine Defined.exR ?_
    intro Y Δ π m u l
    exact witness_def s (H:=H ∘ π) (Spacing.reindex (G:=H) d m) (a.comp (m.ground B)) l
  exact b.congr fun _ => witness.symm

theorem Bad.wide (d : WRel J) : Wide (Bad J) := by
  intro X Γ p h
  exact bad_def s (H:=fun _ => J) (fun _ a b => d a b) h

theorem tail (h : Indexed F) : Indexed (fun i => F (A.raw.S i)) := by
  apply of_graph s
  intro X Γ i y l k
  have q : Defined B Γ (fun u => ∃ j, A.raw.S (i u) = j ∧ F j = y u) := by
    refine Defined.exN ?_
    intro Y Δ π m j a
    exact (Defined.arithmetic s (SetTree.Def.succ A (m.num l) a)).and
      (graph s h a (k.comp (m.ground B)))
  exact q.congr fun i => ⟨fun ⟨_,e,t⟩ => (congrArg F e).trans t,fun b => ⟨_,rfl,b⟩⟩

theorem Bad.move (h : Bad J x) : ∃ y, J x y ∧ Bad J y := by
  obtain ⟨F,p,rfl,q⟩ := h
  exact ⟨_,q _,_,tail s p,rfl,fun i => q _⟩

#print axioms bad_def
#print axioms Bad.move
end Play
end Countable
end Inner

end OneY.WeakTR.Source
