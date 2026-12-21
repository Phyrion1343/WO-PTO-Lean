import OneYTruth.WeakTR.PortShadowCarry

/-! The hidden forest after a split consists of the entire copy belonging to that sibling. -/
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

section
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
variable (sm : AddressMap x u a b g e h)
    (sp : Spine (Twin D g g') e p₂ e' p₃)
    (vis : Preorder (lookup p₂) e)
include sm sp vis

theorem Slab.carry (t : D i j) (l : lookup g (pair k i) v)
    (host : lookup g' (pair k j) v') (q : Hidden D p₀ p₁ i z) (n : mem z d')
    (tile : lookup g' (pair k z) w) : Hidden (Twin D g g') p₂ p₃ v w := by
  obtain ⟨_,mk⟩ := pr.raw.mark (pr.spine.ends t).2
  obtain ⟨_,mk'⟩ := pr.vis.mark (pr.spine.ends t).1
  obtain ⟨_,⟨r,r₀,r₁,r₂,r₃,_,src,_,par,hid⟩,_⟩ :=
    (pr.charge t mk mk').resolve_left (fun y => y.2 _ n q)
  have hidden := fun y z a => ((hid z).mp ⟨y,a⟩).2
  have result := cw.parcel s pr lg ed wd lab raw src par hidden t host
  obtain ⟨y,m⟩ := (hid z).mpr ⟨n,q⟩
  refine result.hidden (j:=y) s sp vis raw.tree sm.size ⟨_,_,_,l,host,t⟩ src ?_ ?_
    ⟨z,m,lg.origin s tile⟩
  · rintro a b ⟨o,c,p⟩ _ ⟨_,_,_,_,r,t₀⟩
    obtain rfl := lg.origin_eq s p (lg.origin s r)
    exact (hidden _ _ c).not_visible s pr.spine pr.vis.tree pr.raw.tree t₀
  rintro a b ⟨o,c,p⟩ _ _ ⟨_,_,_,t₀,r,t₁⟩ m
  have t₂ := hidden _ _ c
  have u₀ := (par.ends c).2
  have u₁ := Slab.hidden_tile s pr lg host t t₂ u₀ p
  have u₂ := (sp.parent (show Twin D g g' _ _ from ⟨_,_,_,t₀,r,t₁⟩)).mpr
    ⟨_,m,_,_,_,l,host,t⟩
  exact cw.child_before s pr lg ed t t₂ u₀ host u₁ t₁ r u₂

theorem Slab.place (q : Hidden D p₀ p₁ i z) (n : mem z d')
    (tile : lookup g' (pair k z) w) :
    ∃ v, lookup g (pair k i) v ∧ Hidden (Twin D g g') p₂ p₃ v w := by
  have r := lg.coordinates tile
  have n₀ := (cw.keep s pr q n).2
  obtain ⟨_,l,_⟩ := sm.total r.1 n₀ (r.2.2.imp_right (cw.side s pr q n).mp)
  obtain ⟨_,t,_⟩ := q.1
  obtain ⟨_,b,_⟩ := lg.total r.1 ((cw.block pr).into t n₀)
    ((sm.coordinates l).2.2.imp_right ((cw.block pr).le sm t n₀).mp)
  exact ⟨_,l,cw.carry s pr lg ed wd lab raw sm sp vis t l b q n tile⟩

end

section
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
variable (sm : AddressMap x u a b g e h)
    (sp : Spine (Twin D g g') e p₂ e' p₃)
    (vis : Preorder (lookup p₂) e)
include sm sp vis

theorem Slab.cover (w : Obj A) (n : mem w e') :
    (∃ v, Twin D g g' v w) ∨
      ∃ i z k v, mem z d' ∧ Hidden D p₀ p₁ i z ∧ lookup g' (pair k z) w ∧
        lookup g (pair k i) v ∧ Hidden (Twin D g g') p₂ p₃ v w := by
  obtain ⟨_,tile⟩ := (lg.pos.onto _).mp n
  obtain ⟨k,z,rfl,_,t,_⟩ := (lg.tiles _).mp (lg.pos.domain.domain tile)
  have m := cw.limit.down pr.raw.tree.ord t
  rcases pr.cover z m with ⟨i,p⟩|⟨i,q⟩
  · have r : mem i u := by
      rcases cw.endpt with ⟨rfl,_⟩|⟨l,_⟩
      · exact (pr.spine.ends p).1
      exact (pr.spine.lt p l).mpr t
    obtain ⟨_,_,b⟩ := Twin.preimage sm lg (cw.block pr) p r tile
    exact .inl ⟨_,b⟩
  obtain ⟨_,l,v⟩ := cw.place s pr lg ed wd lab raw sm sp vis q m tile
  exact .inr ⟨_,_,_,_,m,q,tile,l,v⟩

theorem Slab.source (l : lookup g (pair k i) v) (n : mem w e')
    (p : Hidden (Twin D g g') p₂ p₃ v w) :
    ∃ z, mem z d' ∧ Hidden D p₀ p₁ i z ∧ lookup g' (pair k z) w := by
  obtain ⟨_,_,_,_,m,q,tile,l',v'⟩ :=
    (cw.cover s pr lg ed wd lab raw sm sp vis w n).resolve_left
      (fun ⟨_,b⟩ => p.not_visible s sp vis raw.tree b)
  obtain rfl := p.unique s sp vis raw.tree v'
  obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order l l')
  exact ⟨_,m,q,tile⟩

theorem Slab.receipt (t : D i j) (l : lookup g (pair k i) v)
    (host : lookup g' (pair k j) v')
    (old : Voucher lib arity J D scene key out top p₀ i j d' p₁ f' l₁ m n₀) :
    Voucher lib arity J (Twin D g g') scene key out top p₂ v v' e' p₃ W₁ l₃ m n₀ := by
  have src₀ := fun w (q : mem w e') p => cw.source s pr lg ed wd lab raw sm sp vis l q p
  rcases old with ⟨rfl,y⟩|⟨_,⟨r,r₀,r₁,r₂,r₃,rfl,src,n,par,hid⟩,b⟩
  · refine .inl ⟨rfl,?_⟩
    intro w q p
    obtain ⟨_,k,h,_⟩ := src₀ w q p
    exact y _ k h
  have hidden := fun y z a => ((hid z).mp ⟨y,a⟩).2
  have result := cw.parcel s pr lg ed wd lab raw src par hidden t host
  obtain ⟨g₀,eq⟩ := code_row s result.low result.single src.size (fun _ _ a => (result.ends a).1)
  refine .inr ⟨_,⟨_,_,_,_,g₀,rfl,src,n,eq ▸ result,?_⟩,b⟩
  intro w
  rw [← eq]
  constructor
  · rintro ⟨_,z,a,p⟩
    have r := hidden _ _ a
    have u₀ := (par.ends a).2
    have u₁ := Slab.hidden_tile s pr lg host t r u₀ p
    exact ⟨lg.target s p,cw.carry s pr lg ed wd lab raw sm sp vis t l host r u₀ u₁⟩
  rintro ⟨q,p⟩
  obtain ⟨_,k,h,y⟩ := src₀ w q p
  obtain ⟨_,a⟩ := (hid _).mpr ⟨k,h⟩
  exact ⟨_,_,a,lg.origin s y⟩

end

section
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
variable (sm : AddressMap x u a b g e h)
    (sp : Spine (Twin D g g') e p₂ e' p₃)
    (view : Frame e p₂ W₀ l₂)
include sm sp view

theorem Slab.project
    (words : ∀ {v w y z}, Twin D g g' v w → lookup W₀ v y → lookup W₁ w z →
      Transport Eq (Twin D g g') y z)
    (kinds : ∀ {v w r}, Twin D g g' v w → Kind l₃ w r → Kind l₂ v r)
    (marks : ∀ {k i j v w m n}, lookup g (pair k i) v → lookup g' (pair k j) w →
      D i j → MarkAt l₃ w m → MarkAt l₂ v n →
      Voucher lib arity J D scene key out top p₀ i j d' p₁ f' l₁ m n) :
    Shadow lib arity J (Twin D g g') scene key out top e p₂ W₀ l₂ e' p₃ W₁ l₃ := by
  refine ⟨view,raw,sp,?_,fun t => words t,fun t => kinds t,?_⟩
  · intro w n
    rcases cw.cover s pr lg ed wd lab raw sm sp view.tree w n with t|⟨_,_,_,_,_,_,_,_,q⟩
    · exact .inl t
    exact .inr ⟨_,q⟩
  rintro _ _ _ _ ⟨_,_,_,l,r,t⟩ m n
  exact cw.receipt s pr lg ed wd lab raw sm sp view.tree t l r (marks l r t m n)

end

#print axioms Slab.project

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
