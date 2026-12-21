import OneYTruth.WeakTR.PortSealInduct

/-! The two kinds of one-step answer in §3.1. A query records exactly (m,J] with the clipped R boundary. Both the old catalogue and the good diagrams are immutable sets. -/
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

namespace Seal
open Lengths
variable {m r m' r' e' i' j' k' a' b' : Obj A} {α β γ δ : X → Obj A}

variable {lib good scene top key out u₀ v₀ : Obj A} {σ₀ σ₁ σ₂ σ₃ : X → Obj A}

noncomputable def replyA (r y : Obj A) := pair (tag₀ A) (pair r y)
noncomputable def replyB (r k x : Obj A) := pair (tag₁ A) (triple r k x)

/-- `r` is already clipped. For a call at R the returned boundary is
the predecessor of the seam. Only the current slice and a saved set
of complete states enter the test. -/
def Request (b good lib m r j out : Obj A) :=
  WordAt b m r j ∧ mem m j ∧
  ((mem r j ∧ ∃ k v x, Le m k ∧ mem k j ∧ Clip r m k v ∧
      lookup lib k x ∧ out = replyB v k x) ∨
   (r = j ∧ ∃ v k y, Le m v ∧ Register.Later v k ∧ Le k j ∧
      mem y good ∧ out = replyA v y))

def Query (b good lib key out : Obj A) :=
  ∃ m r j, key = triple m r j ∧ Request b good lib m r j out

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem query_iff : Query b good lib (triple m r j) out ↔ Request b good lib m r j out := by
  refine ⟨?_,fun l => ⟨_,_,_,rfl,l⟩⟩
  rintro ⟨_,_,_,u,v⟩
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj u
  exact v

omit [Nonempty N] [Nonempty R] in
theorem clip_def (u : Shown B Γ p) (v : Shown B Γ q) (a : Shown B Γ l) (t : Shown B Γ α) :
    Defined B Γ (fun z => Clip (p z) (q z) (l z) (α z)) :=
  ((le_def s u v).and (Defined.arithmetic s (t.eq v))).or
    (((le_def s v u).and ((le_def s u a).and (Defined.arithmetic s (t.eq u)))).or
      ((le_def s a u).and (Defined.arithmetic s (t.eq a))))

theorem request_def (b good lib : Obj A) (a : Shown B Γ p) (z : Shown B Γ q)
    (c : Shown B Γ l) (t : Shown B Γ α) :
    Defined B Γ (fun x => Request b good lib (p x) (q x) (l x) (α x)) := by
  refine (word_def s b a z c).and ((Defined.arithmetic s (a.mem c)).and
    (((Defined.arithmetic s (z.mem c)).and (exObj s ?_)).or
      ((Defined.arithmetic s (z.eq c)).and (exObj s ?_))))
  · intro Y Δ π m k h
    refine exObj s ?_
    intro Z Θ ρ n v u
    refine exObj s ?_
    intro T Ξ σ f x w
    let g := (m.trans (n.trans f)).ground B
    let d := h.comp ((n.trans f).ground B)
    let e := u.comp (f.ground B)
    exact (le_def s (a.comp g) d).and ((Defined.arithmetic s (d.mem (c.comp g))).and
      ((clip_def s (z.comp g) (a.comp g) d e).and
        (Defined.arithmetic s (((Expr.const _ lib).entry d w).and
          ((t.comp g).eq ((Expr.const _ (tag₁ A)).pair (e.pair (d.pair w))))))))
  intro Y Δ π m v u
  refine exObj s ?_
  intro Z Θ ρ n k h
  refine exObj s ?_
  intro T Ξ σ f y w
  let g := (m.trans (n.trans f)).ground B
  let d := h.comp (f.ground B)
  let e := u.comp ((n.trans f).ground B)
  exact (le_def s (a.comp g) e).and ((Register.later_def s e d).and
    ((le_def s d (c.comp g)).and
      (Defined.arithmetic s ((w.mem (.const _ good)).and
        ((t.comp g).eq ((Expr.const _ (tag₀ A)).pair (e.pair w)))))))

theorem query_def (b good lib : Obj A) : WRel (Query b good lib) := by
  intro X Γ x y u v
  refine exObj s ?_
  intro Y Δ π m a z
  refine exObj s ?_
  intro Z Θ ρ n r h
  refine exObj s ?_
  intro T Ξ σ f j w
  let g := (m.trans (n.trans f)).ground B
  let d := h.comp (f.ground B)
  let e := z.comp ((n.trans f).ground B)
  exact (Defined.arithmetic s ((u.comp g).eq (e.pair (d.pair w)))).and
    (request_def s b good lib e d w (v.comp g))

#print axioms query_def
end Seal
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
