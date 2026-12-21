import OneYTruth.WeakTR.PortPackB

/-! A real payment at the locked root obtains a one-port program in the given directory. -/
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


def SimpleRecord (b x : Obj A) :=
  Saves b x ∧ Labelled x ∧ Scope b x ∧ SimpleState x

theorem SimpleRecord.step (p : SimpleRecord b x) (h : LockedPlay J b x y) :
    SimpleRecord b y :=
  ⟨p.1.step s h,RunMove.labelled p.2.1 h,p.2.2.1.step s h,p.2.2.2.step s h⟩

theorem packed_seven (bk : Directory s a J) (ba : mem b a)
    (fr : Frozen (LockedPlay J b) J b scene top good lib) (tab : Archive b good lib t)
    (frm : Frame d p₀ f l₀) (sv : SimpleRecord b (Diagram d p₀ f l₀))
    (inside : mem (Diagram d p₀ f l₀) scene) (tip : Bare d p₀ l₀ u)
    (pay : CanPay f l₀ u j) (v : Link f j u (zero A))
    (l : mem (tag₁ A) j) (lim : Le j b)
    (res : Result p₀ f l₀ u (zero A) j h y) (bad : Bad (LockedPlay J b) y) :
    (∃ z, Erase p₀ f l₀ u z ∧ Bad (LockedPlay J b) z) ∨
    ∃ h y m h' z, Issued (LockedPlay J b) (Result p₀ f l₀ u (zero A) j)
      f u (zero A) j h y m h' z ∧ LockedPlay J b (Diagram d p₀ f l₀) y ∧
      mem y scene ∧ mem z good ∧ Installed p₀ f l₀ u m y z ∧ SimpleRecord b z ∧
      Certified J t b m z ∧ ∃ n q w r g, z = Diagram n q w r ∧
      WrappedA t b (tag₁ A) m n q w r g ∧ J (tag₁ A) (Diagram n q g r) := by
  have o := member_ord (Rules.Book.dom bk) ba
  rcases static_seven s bk ba fr tab frm sv.1 sv.2.1 inside tip pay v l o lim res bad
    with k|⟨_,_,m,_,z,q,step,cert,ins⟩
  · exact .inl k
  have copy₀ := q
  obtain ⟨_,_,_,big,_,_,_,_,_,sm,small,ok⟩ := q
  obtain ⟨_,_,p,r⟩ := state_data fr.closed inside
  have i := Result.in_scene s fr.closed fr.numbers frm v big p r
  have k := Result.in_scene s fr.closed fr.numbers frm v small p r
  have g := (fr.states _).mpr ⟨k,fun b => ok ((fr.agrees _ k).mpr b)⟩
  have saved := sv.step s (locked_result s (J:=J) frm tip pay v l sm small)
  refine .inr ⟨_,_,_,_,_,copy₀,step,i,g,ins,saved,cert,?_⟩
  obtain ⟨_,_,_,_,_,rfl,_⟩ := saved.1
  obtain ⟨_,w⟩ := wrapA s cert.word cert.saves (SimpleState.at_diagram.mp saved.2.2.2)
    (Scope.at_diagram.mp saved.2.2.1) (Labelled.unpack.mp saved.2.1) t
  exact ⟨_,_,_,_,_,rfl,w,cert.entry _ (WrappedA.make w)⟩

#print axioms packed_seven

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
