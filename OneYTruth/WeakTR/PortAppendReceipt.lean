import OneYTruth.WeakTR.PortAppendHidden

/-! The old part keeps exactly its old receipts and the new template starts with no debt. -/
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

variable {l₄ : Obj A}
variable (pr : Projection J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (last₀ : D u u') (end₀ : Register.Later u' d')
    (sm : SumScale u r g e) (lg : SumScale u' r g' e') (ord : IsOrd r)
    (sp : Spine (AppendMap D u g g') e p₂ e' p₃)
    (vis : Frame e p₂ W₀ l₂) (raw : Frame e' p₃ W₁ l₃)
    (orig : Preserved p₀ f l₀ u p₂ W₀ l₂) (orig' : Preserved p₁ f' l₁ u' p₃ W₁ l₃)
    (ed : GraftEdges p₀ p₄ u g p₂)
include pr last₀ end₀ sm lg ord sp vis raw orig orig' ed

theorem Projection.append_cover (n : mem z e') :
    (∃ j, AppendMap D u g g' j z) ∨
      ∃ i, mem z d' ∧ Hidden D p₀ p₁ i z ∧ Hidden (AppendMap D u g g') p₂ p₃ i z := by
  rcases (offset_suffix s lg).cover z n with t|⟨_,q⟩
  · have l := pr.raw.tree.ord.1 _ end₀.1 _ t
    rcases pr.cover _ l with ⟨_,p⟩|⟨_,p⟩
    · exact .inl ⟨_,.inl ⟨(pr.spine.lt p last₀).mpr t,p⟩⟩
    exact .inr ⟨_,l,p,pr.append_hidden s last₀ end₀ sm lg ord sp vis raw orig orig' ed l p⟩
  obtain ⟨_,p⟩ := sm.total _ (lg.bound q).1
  exact .inl ⟨_,.inr ⟨_,p,q⟩⟩

theorem Projection.append_range (i z : Obj A) :
    (mem z e' ∧ Hidden (AppendMap D u g g') p₂ p₃ i z) ↔ mem z d' ∧ Hidden D p₀ p₁ i z := by
  constructor
  · rintro ⟨n,q⟩
    obtain ⟨_,m,h,r⟩ := (pr.append_cover s last₀ end₀ sm lg ord sp vis raw orig orig' ed n).resolve_left
      (fun ⟨_,b⟩ => q.not_visible s sp vis.tree raw.tree b)
    obtain rfl := q.unique s sp vis.tree raw.tree r
    exact ⟨m,h⟩
  rintro ⟨n,q⟩
  exact ⟨lg.start.down lg.ord (pr.hidden_before s last₀ end₀ n q).1,
    pr.append_hidden s last₀ end₀ sm lg ord sp vis raw orig orig' ed n q⟩

theorem Projection.append_receipt (q : Receipt J D scene key out top p₀ i j d' p₁ f' l₁ x y) :
    Receipt J (AppendMap D u g g') scene key out top p₂ i j e' p₃ W₁ l₃ x y := by
  have range := pr.append_range s last₀ end₀ sm lg ord sp vis raw orig orig' ed i
  rcases q with ⟨rfl,k⟩|⟨b,⟨_,_,_,_,_,rfl,t,n,l,eq⟩,c⟩
  · refine .inl ⟨rfl,fun z m q => ?_⟩
    obtain ⟨h,r⟩ := (range z).mp ⟨m,q⟩
    exact k z h r
  have before := fun y z a => (pr.hidden_before s last₀ end₀ (l.ends a).2
    ((eq z).mp ⟨y,a⟩).2).1
  exact .inr ⟨_,⟨_,_,_,_,_,rfl,t,n,⟨l.low,l.single,
    fun a => ⟨(l.ends a).1,lg.start.down lg.ord (before _ _ a)⟩,l.all,fun a b => l.lt a b,
    fun a => (orig'.parent (before _ _ a)).trans (l.parent a),
    fun a b => (orig'.label (before _ _ a)).mpr (l.label a b),
    fun a b c => l.word a b ((orig'.word (before _ _ a)).mp c)⟩,
    fun z => (eq z).trans (range z).symm⟩,c⟩

#print axioms Projection.append_receipt

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
