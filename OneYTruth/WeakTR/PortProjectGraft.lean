import OneYTruth.WeakTR.PortAppendReceipt

/-! The projection of a template installation with renamed addresses is another legal installation. -/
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
    (ed : GraftEdges p₀ p₄ u g p₂)
    (lab : GraftData l₀ l₄ u g e l₂) (wd : GraftWords f W₂ u g a h e W₀)
    (ed' : GraftEdges p₁ p₄ u' g' p₃) (lab' : GraftData l₁ l₄ u' g' e' l₃)
    (wd' : GraftWords f' W₂ u' g' a h' e' W₁)
include pr last₀ end₀ sm lg ord ed lab wd ed' lab' wd'

theorem Projection.graft (tm : Template a r p₄ W₂ l₄)
    (p : lookup f u h) (p' : lookup f' u' h') (tab : Tables e p₂ W₀ l₂)
    (raw : Frame e' p₃ W₁ l₃) :
    Projection J (AppendMap D u g g') scene key out top e p₂ W₀ l₂ e' p₃ W₁ l₃ := by
  have src := pr.vis
  have col := pr.columns
  have lt : ∀ i j v w, D i v → D j w → (mem i j ↔ mem v w) := fun _ _ _ _ a b => pr.spine.lt a b
  have orig := graft_preserved s sm ed lab wd
  have orig' := graft_preserved s lg ed' lab' wd'
  have sp := AppendMap.spine s sm lg ord src col last₀ ed lab wd ed' lab' wd' pr.spine
  have words := fun {i v y z} (t : AppendMap D u g g' i v) (l : lookup W₀ i y) (r : lookup W₁ v z) =>
    AppendMap.words s sm lg src col last₀ lt ed lab wd ed' lab' wd' tm p p' t l r
  have kinds : ∀ {i v k}, AppendMap D u g g' i v → Kind l₃ v k → Kind l₂ i k := by
    rintro _ _ _ (⟨n,t⟩|⟨_,t,q⟩) ⟨_,b⟩
    · obtain ⟨_,m⟩ := pr.kind t ⟨_,(orig'.label ((pr.spine.lt t last₀).mp n)).mp b⟩
      exact ⟨_,(orig.label n).mpr m⟩
    exact ⟨_,(graft_label s sm ord lab t).mp ((graft_label s lg ord lab' q).mpr b)⟩
  have vis : Frame e p₂ W₀ l₂ := by
    refine sp.frame s tab raw words (fun _ _ l => wd.closed sm src p sp.all l) kinds ?_
    rintro i ⟨_,q⟩
    rcases (offset_suffix s sm).cover _ (tab.data.domain q) with n|⟨_,t⟩
    · obtain ⟨_,b⟩ := (src.exitT (src.tree.ord.1 _ (pr.spine.ends last₀).1 _ n)
        ⟨_,(orig.label n).mp q⟩).2.1
      exact ⟨_,(orig.label n).mpr b⟩
    obtain ⟨_,b⟩ := (tm.2.2.1.exitT (sm.bound t).1 ⟨_,(graft_label s sm ord lab t).mpr q⟩).2.1
    exact ⟨_,(graft_label s sm ord lab t).mp b⟩
  refine ⟨vis,raw,sp,?_,words,kinds,?_⟩
  · intro z n
    rcases pr.append_cover s last₀ end₀ sm lg ord sp vis raw orig orig' ed n with a|⟨_,_,_,b⟩
    · exact .inl a
    exact .inr ⟨_,b⟩
  rintro i v m n (⟨l,t⟩|⟨_,t,q⟩) ⟨_,b⟩ ⟨_,c⟩
  · exact pr.append_receipt s last₀ end₀ sm lg ord sp vis raw orig orig' ed
      (pr.charge t ⟨_,(orig'.label ((pr.spine.lt t last₀).mp l)).mp b⟩ ⟨_,(orig.label l).mp c⟩)
  have k := tm.2.2.1.data.single ((graft_label s lg ord lab' q).mpr b)
    ((graft_label s sm ord lab t).mpr c)
  refine .inl ⟨(pair_split k).2,fun z m h => ?_⟩
  obtain ⟨l,r⟩ := (pr.append_range s last₀ end₀ sm lg ord sp vis raw orig orig' ed i z).mp ⟨m,h⟩
  exact (offset_suffix s sm).lower t (pr.hidden_before s last₀ end₀ l r).2

#print axioms Projection.graft

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
