import OneYTruth.WeakTR.PortShadowCopies

/-! Splitting the exposed owner lowers only the physical coordinate of its recorded history. -/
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
open Register (Mark Ledger)
variable (book : Ledger J K scene base key t top out c)
include book

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Voucher.uniform (marks : MarkedBy d' l₁ top)
    (q : mem j d') (p : MarkAt l₁ j m)
    (old : Voucher lib arity J D scene key out top p₀ i j d' p₁ f' l₁ m n₀) :
    ∃ h, ∀ k, mem k m → ∃ r, Mark key out top h k r ∧ mem r n₀ ∧
      Voucher lib arity J D scene key out top p₀ i j d' p₁ f' l₁ k r := by
  have small := fun k (b : mem k m) => marks.1.1 _ (marks.2.2 _ _ q p) k b
  rcases old with ⟨rfl,z⟩|⟨_,pack,⟨h,_,l,q,t⟩⟩
  · exact ⟨zero A,fun k b => ⟨k,book.clear (small k b),b,.inl ⟨rfl,z⟩⟩⟩
  refine ⟨h,?_⟩
  intro k b
  obtain ⟨_,r,a⟩ := book.split l t b (small _ b)
  exact ⟨_,r,a,.inr ⟨_,pack,h,_,l,q,r⟩⟩

omit book in

end

section
variable (pr : Shadow lib arity J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (book : Register.Ledger J K scene base key t top out c)
    (sm : AddressMap x d a b g e h) (lg : AddressMap x' d' a b' g' e' h')
    (cut : D x x') (lab : SiblingData l₁ g' x' m e' l₃)
include pr book sm lg cut lab

theorem Shadow.split_data (marks : MarkedBy d' l₁ top)
    (p : MarkAt l₁ x' m) (q : MarkAt l₀ x n₀) :
    ∃ l, SiblingData l₀ g x n₀ e l ∧
      ∀ {k i j v w m n}, lookup g (pair k i) v → lookup g' (pair k j) w →
        D i j → MarkAt l₃ w m → MarkAt l v n →
        Voucher lib arity J D scene key out top p₀ i j d' p₁ f' l₁ m n := by
  have win := pr.spine.whole cut
  obtain ⟨W₂,dec⟩ := (pr.charge cut p q).uniform book marks (pr.spine.ends cut).2 p
  obtain ⟨j,tag⟩ := p
  obtain ⟨l,tot,v⟩ := adjust_graph s book sm lg win pr.vis lab pr.raw tag
    (W₂:=W₂) (fun k m => (dec k m).imp (fun _ r => r.1))
  obtain ⟨_,tag'⟩ := pr.kind cut ⟨_,tag⟩
  obtain rfl := same_mark pr.vis.data q ⟨_,tag'⟩
  refine ⟨l,⟨tot,?_⟩,?_⟩
  · intro i z u
    obtain ⟨_,k,y,r,⟨n,h⟩|⟨eq,_,m',_,a,⟨_,b⟩,c,rfl⟩⟩ := v.get.mp u
    · obtain ⟨_,_,t⟩ := pr.vis.mark (sm.coordinates r).2.1
      obtain rfl := pr.vis.data.single h t
      exact ⟨_,_,_,_,r,t,.inl ⟨n,rfl⟩⟩
    subst y
    have l₁ := Twin.image sm win cut r a
    obtain ⟨_,_,l,h⟩ := lab.label s lg (lg.origin s l₁) b
    obtain ⟨rfl,rfl⟩ := pair_split (pr.raw.data.single l tag)
    obtain ⟨_,_,k',e'⟩ := h.resolve_left (fun n => n.1 rfl)
    obtain ⟨_,rfl⟩ := pair_split e'
    obtain ⟨_,u,h,_⟩ := dec _ k'
    obtain rfl := book_unique book c u
    exact ⟨_,_,_,_,r,tag',.inr ⟨rfl,_,h,rfl⟩⟩

  rintro k i y v' w m' n' a b r ⟨_,p⟩ ⟨_,q⟩
  obtain ⟨_,_,_,t,z⟩ := v.get.mp q
  obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order a t)
  obtain ⟨_,_,l,h⟩ := lab.label s lg (lg.origin s b) p
  rcases z with ⟨ne,q⟩|⟨eq,_,_,_,u,g₀,m₀,p₀⟩
  · have n : y ≠ x' := by
      rintro rfl
      exact ne (pr.spine.inj pr.vis.tree.ord r cut)
    obtain ⟨_,q'⟩ := h.resolve_right (fun t => n t.1)
    obtain ⟨rfl,rfl⟩ := pair_split q'
    exact pr.charge r ⟨_,l⟩ ⟨_,q⟩
  subst i
  obtain rfl := pr.spine.single r cut
  obtain rfl := Twin.single sm lg win u ⟨_,_,_,a,b,r⟩
  obtain rfl := same_mark lab.1 g₀ ⟨_,p⟩
  obtain ⟨_,rfl⟩ := pair_split p₀
  obtain ⟨rfl,rfl⟩ := pair_split (pr.raw.data.single l tag)
  obtain ⟨_,_,k',e'⟩ := h.resolve_left (fun n => n.1 rfl)
  obtain ⟨_,rfl⟩ := pair_split e'
  obtain ⟨_,u,_,h⟩ := dec _ k'
  exact book_unique book u m₀ ▸ h

end

section
variable (book : Register.Ledger J K scene base key t top out c)
    (sm : AddressMap x d a b g e h) (lg : AddressMap x' d' a b' g' e' h')
    (cut : D x x') (pr : Shadow lib arity J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (left : SiblingData l₀ g x n₀ e l₂) (right : SiblingData l₁ g' x' m e' l₃)
include sm lg pr left right

omit [Nonempty R] in
theorem Shadow.split_kinds (q : Twin D g g' v w) (r : Kind l₃ w k) :
    Kind l₂ v k := by
  obtain ⟨_,_,j,l,v,t⟩ := q
  obtain ⟨_,b⟩ := r
  obtain ⟨_,_,h,u⟩ := right.label s lg (lg.origin s v) b
  have eq : ∃ a, lookup l₁ j (pair k a) := by
    rcases u with ⟨_,u⟩|⟨_,_,_,u⟩ <;> obtain ⟨rfl,_⟩ := pair_split u <;> exact ⟨_,h⟩
  obtain ⟨_,a⟩ := pr.kind t eq
  rcases left.at_tile s sm (sm.origin s l) pr.vis.data.single a with
    ⟨_,l⟩|⟨_,_,_,l⟩ <;> exact ⟨_,l⟩

omit sm lg left right in
include cut book in
theorem Shadow.divide (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (marks : MarkedBy d' l₁ top) (lock : x' = zero A → a = zero A)
    (q : Divide d' p₁ f' l₁ x' m a y) :
    ∃ z n, Shadowed lib arity J scene key out top y z ∧ Framed z ∧ Divide d p₀ f l₀ x n a z := by
  obtain ⟨ex,_,g₁,_,_,_,_,_,rfl,b,edges,wd,lab⟩ := q
  have src := pr.vis
  have raw := pr.raw
  have lg := (packed_iff s).mp b
  have rv := sibling_frame s raw ex lg wd lab edges
  obtain ⟨n₀,mk⟩ := src.mark (pr.spine.ends cut).1
  have c := pr.exposed s book marks.2.1 cut ex mk
  obtain ⟨_,g₀,e₀,l⟩ := layout s src.size lg.copies (pr.spine.ends cut).1
  obtain ⟨_,sm⟩ := l.addresses s
  have cw : Slab D d d' p₁ x x' d d' a := ⟨cut,lock,ex.1,.inl ⟨rfl,rfl⟩⟩
  have win := pr.spine.whole cut
  have col := pr.columns
  obtain ⟨L₀,h,k⟩ := pr.split_data s book sm lg cut lab marks ex.2.1 mk
  obtain ⟨P₀,ed⟩ := sibling_edges s src sm cl nums
  obtain ⟨F₀,w⟩ := sibling_words s src sm
  have view := sibling_frame s src c sm w h ed
  have step : Divide d p₀ f l₀ x n₀ a (Diagram e₀ P₀ F₀ L₀) :=
    ⟨c,_,_,_,_,_,_,_,rfl,(packed_iff s).mpr sm,ed,w,h⟩
  have rep := Twin.sibling_spine s sm lg win src raw pr.spine ed edges
  have y := cw.project s pr lg (.inl edges) wd (.inr ⟨_,lab⟩) rv sm rep view
    (fun a b c => Twin.sibling_words s sm lg win src raw col w wd a b c)
    (fun t r => pr.split_kinds s sm lg h lab t r) k
  exact ⟨_,_,y.code s,Framed.unpack.mpr view,step⟩

end

#print axioms Shadow.divide

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
