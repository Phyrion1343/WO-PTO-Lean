import OneYTruth.WeakTR.PortStarEdges

/-! The real-left-boundary invariant across ordinary seams, warm stretches and splitting. -/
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
theorem Frame.letters (frm : Frame d p₀ f l₀) (v : lookup f i w) (n : mem i u)
    (o : IsOrd u) (m : ∀ j, mem j u → ∃ z, D j z) : OnLetters D w := by
  intro a b x h
  obtain ⟨_,_,q⟩ := frm.words.2 _ _ v
  exact m _ (o.1 _ n _ (frm.prior _ _ _ ⟨_,v,_,_,h,(q.limits h).2.1,.inr rfl⟩).2)

variable (base₀ : StarBases f) (frm : Frame d p₀ f l₀)
include base₀ frm

theorem Column.based (r₀ : AddressMap x u a b g e h)
    (step₀ : Input f d x u j a t) (n : Le k a) (l : mem i u)
    (z₀ : Column f h t x u k i z) : StarBase z := by
  rcases z₀ with ⟨_,q⟩|⟨_,⟨_,_,p,y⟩|⟨rfl,k₁,m,r,q,_,_,_,_,p,v,c,_,y,u'⟩⟩
  · exact base₀ _ _ q
  · obtain ⟨_,_,v⟩ := frm.words.2 _ _ p
    exact (base₀ _ _ p).copy v (step₀.defined r₀ n (.inl l) p) y
  have le : Le k₁ a := .inl (n.down r₀.count r.1)
  obtain ⟨_,_,w₀⟩ := step₀.words.2 _ _ v
  obtain ⟨_,w₁,y'⟩ := step₀.shift s r₀ le (.inr rfl) v w₀
  obtain rfl := moved_unique y y'
  obtain ⟨_,_,b₀⟩ := (Link.address step₀.words v).mp step₀.pay
  have cut := (step₀.cuts.at_index q).2.1
  have lm := Le.down (w₀.span b₀).2 w₀.finish cut
  refine (base₀ _ _ p).splice w₁ c u' (.inl lm) ?_
  intro i h
  obtain ⟨a,_,_,l⟩ := frm.initial s v _ _ _ ⟨_,_,b₀⟩
    ⟨h.1,.inl (Le.up h.2 (Le.ord (w₀.span b₀).2 w₀.finish) cut)⟩
  obtain ⟨_,m⟩ := step₀.defined r₀ le (.inr rfl) v _ _ _ l.1
  exact ⟨_,Transport.send y m ⟨_,_,l⟩⟩

omit [Nonempty N] [Nonempty R] in
theorem HotColumn.based (fire : Firing d p₀ f l₀ u x c)
    (r₀ : AddressMap x u a b g e h) (n : Le k a) (l : mem i u)
    (y : HotColumn f l₀ c h x k i z) : StarBase z := by
  rcases y with ⟨_,p⟩|⟨_,⟨_,_,_,_,_,_,_,q⟩|⟨_,_,q,⟨v,t⟩|⟨_,t⟩⟩⟩
  · exact base₀ _ _ p
  · intro a b m
    exact (Outside.ne (.inr (.inl rfl)) _ (triple_inj ((q _).mp m)).2.2).elim
  · obtain ⟨_,_,_,_,_,_,_,m,_,j,r⟩ := t
    have o := (heating_iff s).mp j
    have a := v.real frm fire (frm.full.domain q) q
    refine (base₀ _ _ q).move m (frm.letters q l r₀.ord (fun _ => r₀.full n)) r o.single
      (a.stays m o.pivot _ _) ?_
    intro i j b ij star₀
    have p := (m.limits star₀).2
    have u := p.2.ord m.finish
    have y : mem b c := by
      rcases SetTree.Build.compare _ _ u (Le.ord o.pivot.2 o.ord) with e|e
      · exact e
      obtain ⟨_,k⟩ := a _ _ ⟨_,_,star₀,p.1,.inr rfl⟩ (e.symm.imp id Eq.symm)
      exact (Outside.ne (.inr (.inl rfl)) _ k).elim
    exact .inl ⟨(Le.ord o.pivot.2 o.ord).1 _ y _ (u.1 _ p.1 _ ij),rfl⟩
  obtain ⟨_,_,w⟩ := frm.words.2 _ _ q
  exact (base₀ _ _ q).copy w (frm.letters q l r₀.ord (fun _ => r₀.full n)) t

theorem Divide.based (r : Divide d p₀ f l₀ x m a z) : Based z := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,k,_,p,_⟩ := r
  have sm := (packed_iff s).mp k
  apply Based.at_diagram.mpr
  intro i z t
  obtain ⟨_,_,_,_,g,l,c⟩ := (Exact.get p).mp t
  obtain ⟨_,_,w⟩ := frm.words.2 _ _ l
  exact (base₀ _ _ l).copy w (frm.letters l (frm.full.domain l) frm.tree.ord
    (fun _ => sm.full (sm.coordinates g).1)) c

#print axioms HotColumn.based
#print axioms Divide.based

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
