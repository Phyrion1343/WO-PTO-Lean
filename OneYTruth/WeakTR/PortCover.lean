import OneYTruth.WeakTR.PortReplicaPoints

/-! Transfer of the frame to a whole family of sibling copies or a prefix. -/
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

def Cover (d p f l e p' f' l' : Obj A) :=
  ∀ v, mem v e → ∃ i, ∃ D : Class₂ A, Replica D d p f l e p' f' l' ∧ D i v ∧
    SafeExit d p f l e p' l' i v

theorem cover_frame (frm : Frame d p₀ f l₀) (y : Tables e p₁ f' l₁)
    (c : Cover d p₀ f l₀ e p₁ f' l₁) : Frame e p₁ f' l₁ := by
  refine ⟨y.size,y.edges,y.tree,y.full,y.data,y.words,?_,?_,?_,?_,?_⟩
  · intro v w i h
    have n := y.full.domain (Exists.choose_spec h).1
    obtain ⟨_,_,r,m,_⟩ := c _ n
    exact ⟨n,r.prior frm m h⟩
  · intro v w i h
    obtain ⟨_,_,r,m,_⟩ := c _ (y.full.domain (Exists.choose_spec h).1)
    exact r.meets s frm m h
  · intro v w i h
    obtain ⟨_,_,r,m,_⟩ := c _ (y.full.domain (Exists.choose_spec h).1)
    exact r.path s frm y m h
  · intro v w i h
    obtain ⟨_,_,r,m,_⟩ := c _ (y.full.domain (Exists.choose_spec h).1)
    exact r.capacity frm m h
  intro v n
  obtain ⟨i,_,r,m,k⟩ := c _ n
  exact r.point m (frm.points i (r.ends m).1) k

def Stay (u i v : Obj A) := mem i u ∧ i = v

omit [Nonempty N] [Nonempty R] in
theorem stay_low (u : Obj A) : WRel (Stay u) := fun i v =>
  Defined.arithmetic s ((i.mem (.const _ _)).and (i.eq v))

def Truncate (u p f l p' f' l' : Obj A) :=
  Exact (lookup p) u p' ∧ Exact (lookup f) u f' ∧ Total l' u ∧
  (∀ i k, mem i u → Kind l i k → Kind l' i k) ∧
    ∀ i, mem i u → Kind l i (exitT A) → MarkAt l' i (zero A)

variable (frm : Frame d p₀ f l₀) (last₀ : mem u d)
    (tr : Truncate u p₀ f l₀ p₁ f' l₁)
include frm last₀ tr

omit [Nonempty N] [Nonempty R] in
theorem Truncate.tables : Tables u p₁ f' l₁ := by
  obtain ⟨a,b,c,_⟩ := tr
  have o := member_ord frm.tree.ord last₀
  have t := b.total (frm.full.restrict frm.tree.ord last₀)
  have k : WRel (lookup p₁) := fun i j =>
    Defined.arithmetic s ((Expr.const _ _).entry i j)
  refine ⟨(omega_ord _).1 _ frm.size _ last₀,a.entries,⟨⟨o,k,?_,?_⟩,?_⟩,t,c,⟨?_,?_⟩⟩
  · exact fun _ _ _ p q => frm.tree.single (a.get.mp p).2 (a.get.mp q).2
  · exact fun _ _ h m => frm.tree.back (frm.tree.ord.1 _ last₀ _ h) (a.get.mp m).2
  · intro v x i l m y z
    obtain ⟨_,p,q⟩ := frm.tree.interval _ _ _ (frm.tree.ord.1 _ last₀ _ l) (a.get.mp m).2 y z
    exact ⟨_,a.get.mpr ⟨o.1 _ l _ y,p⟩,q⟩
  · exact fun _ _ _ p q => t.single p q
  intro i v m
  obtain ⟨l,q⟩ := b.get.mp m
  exact ⟨l,(frm.words.2 _ _ q).2⟩

#print axioms cover_frame
#print axioms Truncate.tables
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
