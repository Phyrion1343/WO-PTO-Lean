import OneYTruth.WeakTR.FiniteBinder

/-! Multivalued finite binding. Use it repeatedly to pack pairs and triples of internal indices into a request. -/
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

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

def FiniteFibres (J : Class₂ A) (d b : Obj A) :=
  ∀ i, mem i d → ∀ z, mem z b → ∃ t, mem t b ∧ ∀ v, mem v t ↔ mem v z ∨ J i v

theorem bind_many (n : N) (d : WRel J)
    (h : FiniteFibres J (num A n) b) (p : mem x b) :
    ∃ z, mem z b ∧ ∀ u, mem u z ↔ mem u x ∨ ∃ i, mem i (num A n) ∧ J i u := by
  let T (i : N) := B.test lessIndex n i ∨ ∃ z, mem z b ∧
    ∀ u, mem u z ↔ mem u x ∨ ∃ j, mem j (num A i) ∧ J j u
  have t : Defined B (one N R O) T := by
    let r : Term (one N R O).num id := .inl rfl
    refine (Defined.test _ (Term.const n) r).or (exObj s ?_)
    intro Y Δ π m z k
    refine (Defined.arithmetic s (k.mem (.const _ b))).and (allObj s ?_)
    intro Z Θ ρ l u w
    refine (Defined.arithmetic s (w.mem (k.comp (l.ground B)))).iff
      ((Defined.arithmetic s (w.mem (.const _ x))).or (exObj s ?_))
    intro V Ξ σ o v f
    exact (Defined.arithmetic s (f.mem (Expr.num A (((m.trans l).trans o).num r)))).and
      (d f (w.comp (o.ground B)))
  have v : ∀ i, T i := by
    refine numInd s A t (.inr ⟨x,p,?_⟩) ?_
    · exact fun _ => ⟨Or.inl,fun k => k.resolve_right (fun ⟨_,l,_⟩ => SetTree.zero A _ l)⟩
    intro i k
    by_cases e : B.test lessIndex n (A.raw.S i)
    · exact .inl e
    have l := (A.succ _ _).mp e
    obtain ⟨z,m,r⟩ := k.resolve_left (fun v => A.linear.irrefl _ (A.linear.trans _ _ _ l v))
    obtain ⟨y,b,c⟩ := h _ ((SetTree.lt_num A i n).mpr l) _ m
    refine .inr ⟨y,b,fun u => ?_⟩
    rw [c,r,or_assoc]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro (⟨w,f,g⟩|j)
      · exact ⟨_,(SetTree.successor _ _ _).mpr (.inl f),g⟩
      exact ⟨_,(SetTree.successor _ _ _).mpr (.inr rfl),j⟩
    rintro ⟨w,f,g⟩
    rcases (SetTree.successor _ _ _).mp f with f|rfl
    · exact .inl ⟨w,f,g⟩
    exact .inr g
  exact (v n).resolve_left (A.linear.irrefl _)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem fibres (a : SetTree.Closed b)
    (h : ∀ y, mem y d → ∀ z, J y z → mem z b)
    (un : ∀ y, mem y d → ∀ u v, J y u → J y v → u = v) :
    FiniteFibres J d b := by
  intro i p z k
  by_cases v : ∃ y, J i y
  · obtain ⟨y,t⟩ := v
    obtain ⟨u,l,w⟩ := a.add _ _ k (h _ p _ t)
    exact ⟨u,l,fun q => (w _).trans (or_congr Iff.rfl
      ⟨fun e => e.symm ▸ t,fun g => un _ p _ _ g t⟩)⟩
  exact ⟨z,k,fun _ => ⟨Or.inl,fun g => g.resolve_right (fun t => v ⟨_,t⟩)⟩⟩

#print axioms bind_many
end Local
end Countable
end Inner

end OneY.WeakTR.Source
