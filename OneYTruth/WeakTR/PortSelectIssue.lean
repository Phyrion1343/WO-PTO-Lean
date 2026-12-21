import OneYTruth.WeakTR.PortWitnessScene

/-! The bad successor selection of §3.2 at an arbitrary old-root payment. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Saves.affords (sv : Saves b (Diagram d p₀ f l₀))
    (root : ¬ Kind l₀ (zero A) (normal A)) (v : Link f j u (zero A)) : Le j b := by
  obtain ⟨_,_,_,_,w,h,frm,k,lock,_⟩ := sv
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj h
  obtain ⟨_,cap,sub⟩ := frm.targets _ _ _ v
  obtain ⟨_,w',t,g⟩ := cap.resolve_left (fun a => root a.1)
  obtain rfl := frm.full.single k t
  obtain ⟨_,_,_,p⟩ := g.reads _ ⟨(v.pos frm.words).1,sub⟩
  exact (lock.1.span p).2

/-- The alternatives for a payment to the old root. The saved diagram is the
whole physical diagram after the tail list, with all its previous work. -/
def ChosenIssue (J : Class₂ A) (b t good p f l u j y : Obj A) :=
  ∃ h m h' z, Issued (LockedPlay J b) (Result p f l u (zero A) j)
    f u (zero A) j h y m h' z ∧ mem z good ∧ Installed p f l u m y z ∧
    SimpleRecord b z ∧ Based z ∧ Certified J t b m z ∧
    ∃ n q w r g, z = Diagram n q w r ∧ WrappedA t b (tag₁ A) m n q w r g ∧
      J (tag₁ A) (Diagram n q g r)

theorem choose_issue (bk : Directory s a J) (ba : mem b a)
    (fr : Frozen (LockedPlay J b) J b scene top good lib) (tab : Archive b good lib t)
    (frm : Frame d p₀ f l₀) (sv : SimpleRecord b (Diagram d p₀ f l₀))
    (stars : Based (Diagram d p₀ f l₀)) (root : ¬ Kind l₀ (zero A) (normal A))
    (inside : mem (Diagram d p₀ f l₀) scene) (tip : Bare d p₀ l₀ u)
    (pay : CanPay f l₀ u j) (v : Link f j u (zero A)) (ne : j ≠ tag₁ A)
    (res : Result p₀ f l₀ u (zero A) j h y) (bad : Bad (LockedPlay J b) y) :
    ∃ z, LockedPlay J b (Diagram d p₀ f l₀) z ∧ mem z scene ∧ Bad (LockedPlay J b) z ∧
      (Erase p₀ f l₀ u z ∨ ChosenIssue J b t good p₀ f l₀ u j z) := by
  have pos := v.pos frm.words
  have lt := (first_le pos.2 pos.1).resolve_right (Ne.symm ne)
  rcases packed_seven s bk ba fr tab frm sv inside tip pay v lt
      (sv.1.affords root v) res bad with ⟨z,r,bad⟩|⟨h,z,m,h',w,is,mv,ins,g,k,save,c,wra⟩
  · obtain ⟨_,_,inf,inl⟩ := state_data fr.closed inside
    have q := (frm.prior _ _ _ v).2
    exact ⟨z,RunMove.unpack.mpr ⟨r.frame s frm tip.1.1,frm,
      .inr ⟨_,tip,fun a => SetTree.irrefl _ (a.2 ▸ q),.inl (.inl r)⟩⟩,
      r.in_scene s fr.closed fr.numbers frm tip.1.1 inf inl,bad,.inl r⟩
  have iss := is
  obtain ⟨_,_,_,_,bad,_,_,_,_,sm,small,_⟩ := is
  have star := stars.step s (locked_result s (J:=J) (b:=b) frm tip pay v lt sm small)
  exact ⟨z,mv,ins,bad,.inr ⟨h,m,h',w,iss,g,k,save,star,c,wra⟩⟩

#print axioms choose_issue
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
