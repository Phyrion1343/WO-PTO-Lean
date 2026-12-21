import OneYTruth.WeakTR.PortProjectDivide

/-! Template insertion leaves old hidden forests intact. All columns issued with the template are visible. -/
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

omit sm lg ord sp vis raw orig orig' ed in
theorem Projection.hidden_before (n : mem z d') (h : Hidden D p₀ p₁ i z) :
    mem z u' ∧ mem i u := by
  have q := (end₀.2 _ n).resolve_right (fun t => h.not_visible s pr.spine pr.vis.tree
    pr.raw.tree (t.symm ▸ last₀))
  exact ⟨q,((h.cut s pr.spine pr.vis.tree pr.raw.tree n last₀).mp q).1⟩

theorem Projection.append_hidden (n : mem z d') (h : Hidden D p₀ p₁ i z) :
    Hidden (AppendMap D u g g') p₂ p₃ i z := by
  obtain ⟨j,t,_⟩ := h.1
  obtain ⟨_,mk⟩ := pr.raw.mark (pr.spine.ends t).2
  obtain ⟨_,mk'⟩ := pr.vis.mark (pr.spine.ends t).1
  obtain ⟨_,⟨r,r₀,r₁,r₂,r₃,_,src,_,par,hid⟩,_⟩ :=
    (pr.charge t mk mk').resolve_left (fun y => y.2 _ n h)
  have hidden := fun y z a => ((hid z).mp ⟨y,a⟩).2
  have before := fun y z a => (pr.hidden_before s last₀ end₀ (par.ends a).2 (hidden y z a)).1
  have copy : Parcel (Image r₃ (zero A)) j r r₀ r₁ r₂ e' p₃ W₁ l₃ :=
    ⟨par.low,par.single,fun a => ⟨(par.ends a).1,lg.start.down lg.ord (before _ _ a)⟩,
      par.all,fun p q => par.lt p q,
      fun a => (orig'.parent (before _ _ a)).trans (par.parent a),
      fun a b => (orig'.label (before _ _ a)).mpr (par.label a b),
      fun a b c => par.word a b ((orig'.word (before _ _ a)).mp c)⟩
  obtain ⟨_,a⟩ := (hid z).mpr ⟨n,h⟩
  refine copy.hidden s sp vis.tree raw.tree vis.size
    (.inl ⟨(pr.hidden_before s last₀ end₀ n h).2,t⟩) src ?_ ?_ a
  · rintro y w b _ (⟨_,p⟩|⟨_,_,q⟩)
    · exact (hidden _ _ b).not_visible s pr.spine pr.vis.tree pr.raw.tree p
    exact (offset_suffix s lg).lower q (before _ _ b)
  rintro y w b _ _ (⟨m,p⟩|⟨_,p,_⟩) a
  · exact (hidden _ _ b).2.2 _ _ p (.edge ((orig.parent m).mp a))
  rcases (graft_parent s sm ord ed p).mp a with ⟨_,q⟩|⟨_,_,q⟩
  · exact (Spine.clean pr.raw.tree last₀ end₀ (.edge q) n h).elim
  exact ((offset_suffix s sm).lower q (pr.hidden_before s last₀ end₀ n h).2).elim

#print axioms Projection.append_hidden

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
