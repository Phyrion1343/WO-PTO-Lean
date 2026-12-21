import OneYTruth.WeakTR.PortParcelRow

/-! Words inside the private forest are only renamed, even in the presence of a heating move. -/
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


variable (pr : Projection J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cw : CopyWindow D d d' p₁ x x' u u')
include pr cw
variable (lg : AddressMap x' u' a b' g' e' h')
include lg

variable {E : Class₂ A} {r₀ r₁ r₂ : Obj A}
variable (src : Frame r r₀ r₁ r₂) (par : Parcel E j r r₀ r₁ r₂ d' p₁ f' l₁)
    (hid : ∀ l z, E l z → Hidden D p₀ p₁ i z)
include src par hid

omit lg in
theorem CopyWindow.cold (q : E y z) (c : Obj A) : ¬ Warm f' l₁ c x' z := by
  intro t
  have m : Trace (Link f' c) z x' := t.elim (fun n => n.1.2) And.right
  let P w := ∃ y, E y w
  have p : Wide P := by
    intro X Γ i a
    refine exObj s ?_
    intro Y Δ π r j b
    exact par.low b (a.comp (r.ground B))
  have v := par.columns src pr.raw
  have u : P x' := by
    refine m.induct s (S:=P) (pr.raw.inside c) (par.ends q).2 p ⟨_,q⟩ ?_
    rintro _ _ _ l ⟨_,e⟩
    obtain ⟨_,_,t⟩ := (v.links src pr.raw e).mp l
    exact ⟨_,t⟩
  obtain ⟨_,b⟩ := u
  exact (hid _ _ b).not_visible s pr.spine pr.vis.tree pr.raw.tree cw.cut

omit src par hid cw [Nonempty R] in
theorem Projection.zero_word (n : mem z u') (l : lookup f' z v) :
    Transport Eq (Image h' (zero A)) v v := by
  obtain ⟨_,_,p⟩ := pr.raw.words.2 _ _ l
  refine unchanged_word p (lg.single _) ?_
  intro a b i t
  have r := pr.raw.prior _ _ _ ⟨_,l,_,_,t,(p.limits t).2.1,.inr rfl⟩
  exact lg.original s (lg.ord.1 _ n _ r.2)

def CopyWords (f l g h x u e w : Obj A) :=
  SiblingWords f g h e w ∨ (∃ t, Builds f g h t x u e w) ∨
    ∃ c, HotWords f l c g h x e w

theorem CopyWindow.word
    (wd : CopyWords f' l₁ g' h' x' u' e' W₁) (q : E y z)
    (t : lookup g' (pair k z) w) (o : lookup r₁ y v) (n : lookup W₁ w v') :
    Transport Eq (Through E h' k) v v' := by
  obtain ⟨w₀,m⟩ := pr.raw.word (par.ends q).2
  refine Transport.through (par.word q o m) ?_
  have ne : z ≠ x' := by
    rintro rfl
    exact (hid _ _ q).not_visible s pr.spine pr.vis.tree pr.raw.tree cw.cut
  have eq : ∀ w, lookup f' z w → w₀ = w := fun _ l => pr.raw.full.single m l
  have init : k = zero A → lookup f' z v' → Transport Eq (Image h' k) w₀ v' := by
    rintro rfl l
    obtain rfl := eq _ l
    exact pr.zero_word s lg (lg.coordinates t).2.1 m
  rcases wd with b|⟨_,b⟩|⟨c,b⟩
  · obtain ⟨_,_,_,_,t',l,p⟩ := (Exact.get b).mp n
    obtain ⟨rfl,rfl⟩ := pair_split (lg.pos.injective lg.order t t')
    obtain rfl := eq _ l
    exact p
  · rcases (assembled lg b t).mp n with ⟨r,l⟩|⟨_,⟨_,_,l,a⟩|⟨e,_⟩⟩
    · exact init r l
    · obtain rfl := eq _ l
      exact a
    exact (ne e).elim
  rcases (b.get lg t).mp n with ⟨r,l⟩|⟨_,⟨e,_⟩|⟨_,_,l,r⟩⟩
  · exact init r l
  · exact (ne e).elim
  obtain rfl := eq _ l
  exact (r.resolve_left fun u => cw.cold s pr src par hid q c u.1).2

#print axioms CopyWindow.word

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
