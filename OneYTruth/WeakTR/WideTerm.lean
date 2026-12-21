import OneYTruth.WeakTR.WideSets

/-! Interpret a fixed family of witness requests on the original diagram term codes. Only the witnesses in HC will be requested. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

theorem selected_def (d : WRel J) (a : Shown B Γ p) (b : Shown B Γ q) :
    Defined B Γ (fun u => Letters.Select (J (p u)) (q u)) := by
  refine (Defined.arithmetic s (class_def b)).and ((d a b).and (exObj s ?_))
  intro Y Δ π m i h
  refine (Defined.arithmetic s (Letters.read_def h (b.comp (m.ground B)))).and (allObj s ?_)
  intro Z Θ ρ n j k
  refine (Defined.arithmetic s (k.mem (h.comp (n.ground B)))).imp (allObj s ?_)
  intro T Λ τ u y l
  exact (Defined.arithmetic s (Letters.read_def (k.comp (u.ground B)) l)).imp
    ((Defined.arithmetic s (class_def l)).imp (d (a.comp ((m.trans (n.trans u)).ground B)) l).neg)

theorem request_def (d : WRel J) (g : Shown B Γ p) (r : Shown B Γ q) (z : Shown B Γ l) :
    Defined B Γ (fun s => ∃ i x, q s = call i ∧ Graph.Entry (V A) (p s) i x ∧
      Letters.Select (J x) (l s)) := by
  refine exObj s ?_
  intro Y Δ π m i a
  refine exObj s ?_
  intro Z Θ ρ n x h
  let t := (m.trans n).ground B
  let u := a.comp (n.ground B)
  exact (Defined.arithmetic s ((r.comp t).eq ((Expr.const _ (tag₂ A)).pair u))).and
    ((Defined.arithmetic s ((g.comp t).entry u h)).and (selected_def s d h (z.comp t)))

theorem valid_def (b : Obj A) (d : WRel J) (g : Shown B Γ p) :
    Defined B Γ (fun x => Skolem.Good b J (p x)) := by
  refine allObj s ?_
  intro Y Δ π m i h
  refine allObj s ?_
  intro Z Θ ρ n z k
  let α := g.comp ((m.trans n).ground B)
  let β := h.comp (n.ground B)
  exact (Defined.arithmetic s (α.entry β k)).imp
    ((Defined.arithmetic s ((k.mem (Expr.const _ b)).and
      (β.eq ((Expr.const _ (tag₀ A)).pair k)))).or
      ((Defined.arithmetic s (Skolem.cons_def α β k)).or (request_def s d α β k)))

theorem eval_def (b : Obj A) (d : WRel J) : WRel (Value b J) := by
  intro X Γ i z x y
  refine exObj s ?_
  intro Y Δ π m g l
  exact (valid_def s b d l).and (Defined.arithmetic s
    (l.entry (x.comp (m.ground B)) (y.comp (m.ground B))))

theorem answers (b : Obj A) (d : WRel J) : Replies (Coded b J) J := by
  rintro x ⟨i,g,k,u⟩ l
  obtain ⟨y,v⟩ := Wide.select s (P:=J x) (fun h => d (Expr.const _ _) h) l
  exact ⟨_,⟨_,extend k (.inr (.inr ⟨i,x,rfl,u,v⟩))⟩,v.2.1⟩

#print axioms answers
end Inner

end OneY.WeakTR.Source
