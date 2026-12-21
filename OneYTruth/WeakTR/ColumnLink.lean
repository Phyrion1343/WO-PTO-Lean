import OneYTruth.WeakTR.ColumnHull

/-! At the height of the closed domain, global and local incoming edges agree at every strictly earlier sender. Induction is on prices, not endpoints. -/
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

namespace Language
variable (M : Language A) {H E : X → Class₂ A} {v₁ v₂ v₃ : X → Obj A} {c u k w : Obj A}

variable {M} (C : M.Column d K)
include C

theorem Column.link (o : IsOrd x)
    (p : ∀ i, mem i d → ∀ v, Param x v → M.ask K i v →
      ∃ w, mem w x ∧ M.check M.archive K i v w) :
    ∀ i, mem i d → (∀ y, mem y x → (K i y ↔ M.edge i y x)) ∧
      (∀ v, Param x v → (M.ask K i v ↔ M.requests x i v)) := by
  let P (i : Obj A) := mem i d → (∀ y, mem y x → (K i y ↔ M.edge i y x)) ∧
      (∀ v, Param x v → (M.ask K i v ↔ M.requests x i v))
  have a : Wide P := by
    intro X Γ i k
    refine (Defined.arithmetic s (k.mem (.const _ d))).imp ((allObj s ?_).and (allObj s ?_))
    · intro Y Δ π m y l
      let r := k.comp (m.ground B)
      exact (Defined.arithmetic s (l.mem (.const _ x))).imp
        ((C.wide r l).iff (M.edge_def s r l (.const _ x)))
    intro Y Δ π m y l
    let r := k.comp (m.ground B)
    exact (param_def s (.const _ x) l).imp
      ((M.ask_def s (E:=fun _ => K) (fun _ a b => C.wide a b) r l).iff
        (M.request_def s (.const _ x) r l))
  refine Wide.induct s (P:=P) a ?_
  intro i h k
  have l (j) (t : mem j i) := (h j t (C.ord.1 _ k _ t)).1
  have b (v) (w) (r : mem w x) :
      M.check M.archive K i v w ↔ M.check M.archive (M.incoming x) i v w :=
    M.localize (member_ord o r) (fun _ _ _ => Iff.rfl)
      (fun _ t _ e => l _ t _ (e.elim (fun a => o.1 _ r _ a) (fun a => a.symm ▸ r)))
  have t (v) (q : Param x v) : M.ask K i v ↔ M.requests x i v := by
    constructor
    · intro z
      obtain ⟨w,r,f⟩ := p _ k _ q z
      exact ⟨w,r,(b v w r).mp f⟩
    rintro ⟨w,r,f⟩
    exact ⟨w,member_ord o r,(b v w r).mpr f⟩
  refine ⟨?_,t⟩
  intro y u
  rw [C.eq k y,M.edge_eq s o i y,and_iff_right u,and_iff_right (member_ord o u)]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun j => imp_congr_right fun r => l j r _ u) ?_)
  exact forall_congr' fun v => imp_congr_right fun q => iff_congr (t _ (q.up o u)) Iff.rfl

theorem Column.high (o : IsOrd a) (m : mem d a) :
    ∃ x, IsOrd x ∧ mem a x ∧ ∀ i, mem i d → K i x := by
  obtain ⟨x,u,l,p⟩ := C.close s o m
  have h := C.link s u p
  have q : Wide (fun i => mem i d → K i x) :=
    fun t => (Defined.arithmetic s (t.mem (.const _ d))).imp (C.wide t (.const _ x))
  refine ⟨x,u,l,Wide.induct s (P:=fun i => mem i d → K i x) q ?_⟩
  intro i v k
  exact (C.eq k x).mpr ⟨u,.inl (u.1 _ l _ (o.1 _ m _ k)),
    fun _ e => v _ e (C.ord.1 _ k _ e),(h i k).2⟩

#print axioms Column.high
end Language
end Local
end Countable
end Inner

end OneY.WeakTR.Source
