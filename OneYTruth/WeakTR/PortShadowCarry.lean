import OneYTruth.WeakTR.PortShadowWindow

/-! Siblings carry the same test state. The old root stays at zero, even for the single root copy. -/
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

variable {arity : Obj A}

variable (pr : Shadow lib arity J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cw : Slab D d d' p₁ x x' u u' a)
include pr cw
variable (lg : AddressMap x' u' a b' g' e' h')
include lg

variable (ed : CopyEdges D p₁ g' h' x' u' u d' p₃)
    (wd : SiblingWords f' g' h' e' W₁)
    (lab : Labels l₁ g' e' l₃ ∨ ∃ m, SiblingData l₁ g' x' m e' l₃)
    (raw : Frame e' p₃ W₁ l₃)
include ed wd lab raw

variable {E : Class₂ A} {r₀ r₁ r₂ : Obj A}
variable (src : Frame r r₀ r₁ r₂) (par : Mirrored E lib arity j r r₀ r₁ r₂ d' p₁ f' l₁)
    (hid : ∀ l z, E l z → Hidden D p₀ p₁ i z)
include src par hid

omit pr ed wd lab raw src par hid in
omit [Nonempty R] in
theorem Slab.old_root (n : Le k a) : Image h' k (zero A) (zero A) := by
  rcases at_zero (member_ord lg.ord lg.first) with h|h
  · have m : Le k (zero A) := cw.locked h.symm ▸ n
    obtain rfl := m.resolve_left (SetTree.zero A _)
    exact lg.original s (h.symm ▸ lg.first)
  exact lg.fixed n h

omit ed lab raw src hid in
theorem Slab.agree (q : E y z) (tile : lookup g' (pair k z) w)
    (o : lookup r₁ y v) (n : lookup W₁ w v') :
    ∃ c, Word (zero A) c v ∧ Word (zero A) c v' ∧
      Reflects (Through E h' k) lib arity v v' := by
  obtain ⟨_,_,_,w₀,t',l,p⟩ := (Exact.get wd).mp n
  obtain ⟨rfl,rfl⟩ := pair_split (lg.pos.injective lg.order tile t')
  obtain ⟨c,len,len',cmp⟩ := par.word q o l
  have rk := (lg.coordinates tile).1
  have root := cw.old_root s lg rk
  have on₀ : OnLetters (Image h' k) w₀ := by
    intro a b i u
    have m : Link f' b z i := ⟨_,l,_,_,u,(len'.limits u).2.1,.inr rfl⟩
    exact lg.full rk (lg.ord.1 _ (lg.coordinates tile).2.1 _ (pr.raw.prior _ _ _ m).2)
  have motion : ReflectMotion E Eq (Image h' k) (Through E h' k) Eq c c v w₀ := by
    exact ⟨unchanged len.finish,(fun _ _ _ _ _ _ _ => rfl),
      fun _ _ _ a b => a.symm.trans b,lg.single _,root,
      by rintro _ _ h rfl; exact lg.origin_eq s h root,
      on₀,by rintro i j _ _ t rfl r; exact ⟨_,t,r⟩⟩
  have size := Transport.retains s p len' (image_low s _ _) (lg.single _) on₀
  exact ⟨_,len,size,Reflects.motion cmp motion len len' len size
    (unchanged_word len (fun _ _ _ a b => a.symm.trans b) (fun _ _ _ _ => rfl)) p⟩

theorem Slab.parcel (t : D i j) (host : lookup g' (pair k j) v) :
    Mirrored (Through E h' k) lib arity v r r₀ r₁ r₂ e' p₃ W₁ l₃ := by
  have tile {l z w} (y : E l z) (p : Image h' k z w) :=
    Slab.hidden_tile s pr lg host t (hid _ _ y) (par.ends y).2 p
  have tot : ∀ l, mem l r → ∃ w, Through E h' k l w := by
    intro l m
    obtain ⟨z,a⟩ := par.all _ m
    obtain ⟨_,b⟩ := lg.full (lg.coordinates host).1
      (cw.keep s pr (hid _ _ a) (par.ends a).2).1
    exact ⟨_,_,a,b⟩
  refine ⟨through_low s par.low _ _,Through.single lg par.single _,?_,tot,?_,?_,?_,?_,?_⟩
  · rintro _ _ ⟨_,y,p⟩
    exact ⟨(par.ends y).1,lg.target s p⟩
  · rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact (par.lt a c).trans (lg.row_lt (tile a b) (tile c d)).symm
  · rintro l w z ⟨o,a,b⟩
    have back : ∀ z, (RootAt r₀ l ∧ z = v) ∨
        (∃ y, lookup r₀ l y ∧ Through E h' k y z) → lookup p₃ w z := by
      rintro _ (⟨r,rfl⟩|⟨_,r,_,c,d⟩)
      · exact cw.edge s pr lg ed (hid _ _ a) (tile a b)
          ((par.parent a).mpr (.inl ⟨r,rfl⟩)) host
      exact cw.edge s pr lg ed (hid _ _ a) (tile a b)
        ((par.parent a).mpr (.inr ⟨_,r,c⟩)) (tile c d)
    refine ⟨fun p => ?_,back z⟩
    by_cases n : RootAt r₀ l
    · exact .inl ⟨n,raw.tree.single p (back _ (.inl ⟨n,rfl⟩))⟩
    obtain ⟨y,r⟩ : ∃ y, lookup r₀ l y := Classical.byContradiction fun u =>
      n fun _ q => u ⟨_,q⟩
    obtain ⟨a',b'⟩ := tot _ (src.tree.inside _ _ (par.ends a).1 r)
    obtain rfl := raw.tree.single p (back _ (.inr ⟨_,r,b'⟩))
    exact .inr ⟨_,r,b'⟩
  · rintro l w z ⟨o,a,b⟩ p
    have e := tile a b
    rcases lab with g|⟨_,g⟩
    · exact (label_at lg g e).mpr (par.label a p)
    obtain ⟨_,_,r⟩ := src.mark (par.ends a).1
    obtain rfl := src.data.single p r
    exact ((g.at_tile s lg b pr.raw.data.single (par.label a r)).resolve_right
      (fun n => (hid _ _ a).not_visible s pr.spine pr.vis.tree pr.raw.tree
        (n.1.symm ▸ cw.cut))).2
  · rintro _ _ ⟨_,p,q⟩ rfl
    exact par.off p (lg.origin_eq s q (cw.old_root s lg (lg.coordinates host).1))
  rintro l w x y ⟨o,a,b⟩ m n
  exact cw.agree s pr lg wd par a (tile a b) m n

#print axioms Slab.parcel

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
