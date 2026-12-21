import OneYTruth.WeakTR.PortFinite

/-! Form images and select subsets of internally finite sets. The relation may use class parameters, including a previously obtained book. -/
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

namespace SmallSet
open SetTree (IsFinite Adjoin Image)
variable {r m : Obj A} {α β γ δ : X → Obj A}

theorem link_def (k : WRel J) (h : Shown B Γ p) (u : Shown B Γ q) :
    Defined B Γ (fun t => ∀ z, mem z (q t) ↔ ∃ y, mem y (p t) ∧ J y z) := by
  refine allObj s ?_
  intro Y Δ π m z l
  refine (Defined.arithmetic s (l.mem (u.comp (m.ground B)))).iff (exObj s ?_)
  intro Z Θ ρ n y w
  exact (Defined.arithmetic s (w.mem (h.comp ((m.trans n).ground B)))).and (k w (l.comp (n.ground B)))

theorem finite_image (k : WRel J) (r : ∀ x y z, J x y → J x z → y = z) (u : IsFinite a) :
    ∃ b, IsFinite b ∧ ∀ z, mem z b ↔ ∃ y, mem y a ∧ J y z := by
  let P (a : Obj A) := ∃ b, IsFinite b ∧ ∀ z, mem z b ↔ ∃ y, mem y a ∧ J y z
  have l : Wide P := by
    intro X Γ a h
    refine exObj s ?_
    intro Y Δ π m b e
    exact (Defined.arithmetic s e.fin).and (link_def s (J:=J) k (h.comp (m.ground B)) e)
  refine induct s (S:=P) l ⟨_,empty A,fun z => iff_of_false (SetTree.zero A _)
    (fun ⟨_,u,_⟩ => SetTree.zero A _ u)⟩ ?_ u
  rintro y x z ⟨b,m,h⟩ q
  by_cases e : ∃ v, J x v
  · obtain ⟨v,g⟩ := e
    obtain ⟨c,t⟩ := SetTree.adjoin b v
    refine ⟨_,add m t,fun j => ?_⟩
    rw [t,h]
    constructor
    · rintro (⟨w,l,p⟩|rfl)
      · exact ⟨_,(q _).mpr (.inl l),p⟩
      exact ⟨_,(q _).mpr (.inr rfl),g⟩
    rintro ⟨w,l,t⟩
    rcases (q _).mp l with l|rfl
    · exact .inl ⟨w,l,t⟩
    exact .inr (r _ _ _ t g)
  refine ⟨b,m,fun z => (h _).trans (exists_congr fun w => ?_)⟩
  rw [q]
  exact ⟨fun ⟨v,h⟩ => ⟨.inl v,h⟩,fun ⟨v,h⟩ =>
    ⟨v.resolve_right (fun p => e ⟨_,p ▸ h⟩),h⟩⟩

theorem select (p : Wide S) (u : IsFinite a) :
    ∃ b, IsFinite b ∧ ∀ z, mem z b ↔ mem z a ∧ S z := by
  let E (x y : Obj A) := x = y ∧ S y
  have w : WRel E := fun h v => (Defined.arithmetic s (h.eq v)).and (p v)
  obtain ⟨b,k,r⟩ := finite_image s (J:=E) w (fun _ _ _ i j => i.1.symm.trans j.1) u
  refine ⟨b,k,fun z => (r _).trans ⟨?_,fun ⟨u,v⟩ => ⟨z,u,rfl,v⟩⟩⟩
  rintro ⟨_,m,rfl,h⟩
  exact ⟨m,h⟩

theorem sub (u : IsFinite a) (h : ∀ z, mem z b → mem z a) : IsFinite b := by
  obtain ⟨c,m,n⟩ := select s (S:=fun z => mem z b)
    (fun w => Defined.arithmetic s (w.mem (.const _ _))) u
  have e := SetTree.ext (x:=c) (y:=b) fun z => (n _).trans (and_iff_right_of_imp (h _))
  exact e ▸ m

theorem union (p : IsFinite a) (u : IsFinite b) :
    ∃ c, IsFinite c ∧ ∀ z, mem z c ↔ mem z a ∨ mem z b := by
  let T (x : Obj A) := ∃ c, IsFinite c ∧ ∀ z, mem z c ↔ mem z x ∨ mem z b
  have k : Wide T := by
    intro X Γ x h
    refine exObj s ?_
    intro Y Δ π m c r
    refine (Defined.arithmetic s r.fin).and (allObj s ?_)
    intro Z Θ ρ n z t
    exact Defined.arithmetic s ((t.mem (r.comp (n.ground B))).iff
      ((t.mem (h.comp ((m.trans n).ground B))).or (t.mem (.const _ b))))
  refine induct s (S:=T) k ⟨b,u,fun z => (or_iff_right (SetTree.zero _ _)).symm⟩ ?_ p
  rintro x y z ⟨v,t,m⟩ n
  obtain ⟨w,g⟩ := SetTree.adjoin v y
  refine ⟨_,add t g,fun k => ?_⟩
  rw [g,m,n]
  tauto

#print axioms finite_image
#print axioms sub
#print axioms union
end SmallSet
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
