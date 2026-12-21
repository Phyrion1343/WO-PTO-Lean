import OneYTruth.WeakTR.PortSaveRoot

/-! Section 3.2, equation (7). Both diagrams use the full physical record before projection. -/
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


theorem locked_result (frm : Frame d p₀ f l₀) (tip : Bare d p₀ l₀ u)
    (pay : CanPay f l₀ u j) (v : Link f j u (zero A)) (l : mem (tag₁ A) j)
    (n : ListAt f u (zero A) j a t) (res : Result p₀ f l₀ u (zero A) j t y) :
    LockedPlay J b (Diagram d p₀ f l₀) y := by
  have first : j ≠ tag₁ A := by rintro rfl; exact SetTree.irrefl _ l
  have pos := (frm.prior _ _ _ v).2
  refine RunMove.unpack.mpr ⟨frm.framed s v res,frm,.inr ⟨_,tip,
    fun h => SetTree.irrefl _ (h.2 ▸ pos),.inl ?_⟩⟩
  rcases at_zero n.ord with rfl|m
  · exact .inl (res.erase s n frm.tree tip.1.1)
  exact .inr (.inl ⟨_,_,_,_,pay,v,fun h => first h.2.2,m,n,res⟩)

structure Certified (J : Class₂ A) (t b m z : Obj A) : Prop where
  word : WordAt b (tag₁ A) m b
  proper : mem m b
  saves : Saves b z
  labelled : Labelled z
  entry : ∀ y, MakeA t b (tag₁ A) m z y → J (tag₁ A) y

theorem static_seven (bk : Directory s a J) (ba : mem b a)
    (fr : Frozen (LockedPlay J b) J b scene top good lib) (tab : Archive b good lib t)
    (frm : Frame d p₀ f l₀) (sv : Saves b (Diagram d p₀ f l₀))
    (lab : Labelled (Diagram d p₀ f l₀)) (inside : mem (Diagram d p₀ f l₀) scene)
    (tip : Bare d p₀ l₀ u) (pay : CanPay f l₀ u j) (v : Link f j u (zero A))
    (l : mem (tag₁ A) j) (o : IsOrd b) (lim : Le j b)
    (res : Result p₀ f l₀ u (zero A) j h y) (bad : Bad (LockedPlay J b) y) :
    (∃ z, Erase p₀ f l₀ u z ∧ Bad (LockedPlay J b) z) ∨
    ∃ h y m h' z, Issued (LockedPlay J b) (Result p₀ f l₀ u (zero A) j)
      f u (zero A) j h y m h' z ∧ LockedPlay J b (Diagram d p₀ f l₀) y ∧
      Certified J t b m z ∧ Installed p₀ f l₀ u m y z := by
  have low : WRel (LockedPlay J b) := RunMove.low s (bk.wide s) _ _
  obtain ⟨_,_,inf,inl⟩ := state_data fr.closed inside
  obtain ⟨n,lst⟩ : ∃ n, ListAt f u (zero A) j n h := by
    obtain ⟨_,_,_,_,_,r,_⟩ := res
    exact ⟨_,r⟩
  rcases seven s fr low frm.tree sv.rooted (frm.input v lst) res bad o lim l inf inl
      (frm.data.restrict frm.tree.ord tip.1.1) with q|⟨_,_,_,_,_,_,_,_,is,g,w,c,u₀⟩
  · exact .inl q
  have iss := is
  obtain ⟨_,_,r₀,r₁,_,_,cut,_,_,r₂,r₃,_⟩ := is
  have step := locked_result s (J:=J) (b:=b) frm tip pay v l r₂ r₃
  have save := sv.step s step
  have m := lim.down o cut.1
  refine .inr ⟨_,_,_,_,_,iss,locked_result s frm tip pay v l r₀ r₁,
    ⟨w,m,save,RunMove.labelled lab step,?_⟩,u₀⟩
  intro y made
  exact archive_correct s bk ba fr tab w _ c y
    ⟨_,.inr (.inl ⟨_,_,_,rfl,w,m,table_ceiling tab g w m,save,made⟩)⟩

#print axioms static_seven

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
