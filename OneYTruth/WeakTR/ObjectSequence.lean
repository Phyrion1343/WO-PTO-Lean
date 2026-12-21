import OneYTruth.WeakTR.ObjectCollection

/-! Dependent choice for internally countable sets. Witnesses are a single coded sequence, even with class parameters. -/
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

def Indexed (f : N → Obj A) := ∃ U, ∀ i, names A U i (f i)

variable {F : N → Obj A}

theorem graph (p : Indexed F) : WPredicate (fun i v => F i = v) := by
  intro X Γ i v a b
  obtain ⟨U,g⟩ := p
  exact (names_def s (Term.const U) a b).congr fun x =>
    ⟨names.single (g _),fun h => h ▸ g _⟩

theorem range (p : Indexed F) : ∃ x, ∀ v, mem v x ↔ ∃ i, F i = v := by
  obtain ⟨U,g⟩ := p
  obtain ⟨x,h⟩ := gather s A U
  refine ⟨x,fun v => (h v).trans (exists_congr fun i => ?_)⟩
  exact ⟨names.single (g i),fun h => h ▸ g i⟩

theorem dep (d : WRel J) (total : ∀ x, ∃ y, J x y) (a : Obj A) :
    ∃ f, Indexed f ∧ f A.raw.zero = a ∧ ∀ i, J (f i) (f (A.raw.S i)) := by
  let T (U V : R) := ∀ x, Presents A U x → ∃ y, Presents A V y ∧ J x y
  have q : RealRel B T := by
    intro X Γ u v g h
    refine allObj s ?_
    intro Y Δ π m x p
    refine (presents_def s (m.real g) p).imp (exObj s ?_)
    intro Z Θ ρ n y t
    exact (presents_def s ((m.trans n).real h) t).and (d (p.comp (n.ground B)) t)
  have k (U : R) : ∃ V, T U V := by
    by_cases l : ∃ x, Presents A U x
    · obtain ⟨x,h⟩ := l
      obtain ⟨y,j⟩ := total x
      obtain ⟨V,b⟩ := give s y
      exact ⟨V,fun z p => ⟨y,b,same rfl h p ▸ j⟩⟩
    exact ⟨U,fun x p => (l ⟨x,p⟩).elim⟩
  obtain ⟨U,p⟩ := give s a
  obtain ⟨L,g,w,z,h⟩ := dependent_choice s A (p:=T) q k U
  have has : ∀ i, ∃ x, names A L i x := by
    refine numInd s A ?_ ⟨a,_,w _,rename z.symm p⟩ ?_
    · refine exObj s ?_
      intro Y Δ π m x l
      exact names_def s (Term.const L) (m.num (show Term (one N R O).num id from .inl rfl)) l
    rintro i ⟨x,V,b,c⟩
    obtain ⟨y,r,_⟩ := h i x (rename (slice.unique b (w i)) c)
    exact ⟨y,_,w _,r⟩
  choose f r using has
  have b (i) : Presents A (g i) (f i) := by
    obtain ⟨V,l,p⟩ := r i
    exact rename (slice.unique l (w i)) p
  refine ⟨f,⟨L,r⟩,same z (b _) p,fun i => ?_⟩
  obtain ⟨y,c,k⟩ := h i _ (b i)
  exact same rfl c (b _) ▸ k

#print axioms dep
end Countable
end Inner

end OneY.WeakTR.Source
