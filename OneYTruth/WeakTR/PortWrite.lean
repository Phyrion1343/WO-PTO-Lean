import OneYTruth.WeakTR.PortOneCopy

/-! A strict decrease at the actual visible host is one legal split, even with the single-root restriction. -/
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


def WriteMark (l x m i z : Obj A) :=
  ∃ k j, lookup l i (pair k j) ∧ ((i = x ∧ z = pair k m) ∨ (i ≠ x ∧ z = pair k j))

theorem writeMark_low (l₀ : Shown B Γ p) (x₀ : Shown B Γ q) (m₀ : Shown B Γ l) (i₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => WriteMark (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((l₀.comp ((m1.trans m2).ground B)).entry (i₀.comp ((m1.trans m2).ground B)) ((h1.comp (m2.ground B)).pair h2)))
      (Defined.or (Defined.and (Defined.arithmetic s ((i₀.comp ((m1.trans m2).ground B)).eq (x₀.comp ((m1.trans m2).ground B))))
          (Defined.arithmetic s ((z₀.comp ((m1.trans m2).ground B)).eq ((h1.comp (m2.ground B)).pair (m₀.comp ((m1.trans m2).ground B))))))
        (Defined.and ((Defined.arithmetic s ((i₀.comp ((m1.trans m2).ground B)).eq (x₀.comp ((m1.trans m2).ground B))))).neg
          (Defined.arithmetic s ((z₀.comp ((m1.trans m2).ground B)).eq ((h1.comp (m2.ground B)).pair h2)))))))


variable (frm : Frame d p₀ f l₀)
include frm
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem write_function (x m : Obj A) : MapOn (WriteMark l₀ x m) d := by
  intro i h
  obtain ⟨_,_,t⟩ := frm.mark h
  by_cases y : i = x
  · refine ⟨_,⟨_,_,t,.inl ⟨y,rfl⟩⟩,?_⟩
    rintro _ ⟨_,_,k,⟨_,rfl⟩|⟨p,_⟩⟩
    · rw [(pair_split (frm.data.single k t)).1]
    exact (p y).elim
  refine ⟨_,⟨_,_,t,.inr ⟨y,rfl⟩⟩,?_⟩
  rintro _ ⟨_,_,k,⟨p,_⟩|⟨_,rfl⟩⟩
  · exact (y p).elim
  exact frm.data.single k t

theorem single_split (q : Exposed d p₀ l₀ x m) (a₀ : mem k m) :
    ∃ v, Exact (WriteMark l₀ x k) d v ∧ Frame d p₀ f v ∧
      Divide d p₀ f l₀ x m (zero A) (Diagram d p₀ f v) := by
  obtain ⟨_,g',e',p⟩ := layout s frm.size (show mem (zero A) (omega A) from
    full A A.raw.zero) (q.inside frm)
  obtain ⟨_,r⟩ := p.addresses s
  have er := one_range s r
  subst e'
  obtain ⟨v,_,t⟩ := graph s (D:=WriteMark l₀ x k)
    (fun i z => writeMark_low s (.const _ _) (.const _ _) (.const _ _) i z)
    (finite_num s frm.size) (write_function frm x k)
  have wd := one_words s r frm
  have ed := one_edges s r frm
  have l : SiblingData l₀ g' x m d v := by
    refine ⟨t.total (write_function frm _ _),?_⟩
    intro i z h
    obtain ⟨n,_,_,c,u⟩ := t.get.mp h
    refine ⟨_,_,_,_,r.initial s n,c,?_⟩
    rcases u with ⟨w,y⟩|p
    · exact .inr ⟨w,_,a₀,y⟩
    exact .inl p
  exact ⟨_,t,sibling_frame s frm q r wd l ed,q,_,_,_,_,_,_,_,rfl,
    (packed_iff s).mpr r,ed,wd,l⟩

theorem paid_step (q : Exposed d p₀ l₀ x m) (a₀ : mem k m) (J : Class₂ A) (o b : Obj A) :
    ∃ v, Exact (WriteMark l₀ x k) d v ∧ Frame d p₀ f v ∧
      RunMove J o b (Diagram d p₀ f l₀) (Diagram d p₀ f v) := by
  obtain ⟨_,t,h,r⟩ := single_split s frm q a₀
  exact ⟨_,t,h,RunMove.unpack.mpr ⟨Framed.unpack.mpr h,frm,.inl ⟨_,_,_,fun _ => rfl,r⟩⟩⟩

#print axioms paid_step

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
