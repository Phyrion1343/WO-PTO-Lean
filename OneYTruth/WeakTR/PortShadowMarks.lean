import OneYTruth.WeakTR.PortShadowLow

/-! The history coordinate dominates the physical mark until a hidden forest exits. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Hides.some (p : Hides D lib arity p₀ i u e p₁ f' l₁ y) :
    ∃ v, mem v e ∧ Hidden D p₀ p₁ i v := by
  obtain ⟨_,_,_,_,_,_,_,m,q,t⟩ := p
  obtain ⟨v,h⟩ := q.all _ m
  exact ⟨v,(t v).mp ⟨_,h⟩⟩

variable {n : Obj A}
variable (book : Register.Ledger J K scene b g t a h c) (z₀' : mem (zero A) a)
include book z₀'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Voucher.positive (r : Voucher lib arity J D scene g h a p₀ i u e p₁ f' l₁ m n)
    (k : mem (zero A) m ∨ ∃ v, mem v e ∧ Hidden D p₀ p₁ i v) : mem (zero A) n := by
  rcases r with ⟨rfl,q⟩|⟨_,_,b⟩
  · exact k.resolve_right (fun ⟨_,v,t⟩ => q _ v t)
  exact b.exit book z₀'

omit z₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Voucher.bound (r : Voucher lib arity J D scene g h a p₀ i u e p₁ f' l₁ m n)
    (k : mem m a) : mem n c := by
  rcases r with ⟨rfl,_⟩|⟨_,_,b⟩
  · exact book.scale.extends k
  exact b.bound book

omit z₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Voucher.split (r : Voucher lib arity J D scene g h a p₀ i u e p₁ f' l₁ m n)
    (q : mem k m) (v : mem k a) :
    ∃ r, Voucher lib arity J D scene g h a p₀ i u e p₁ f' l₁ k r ∧ mem r n := by
  rcases r with ⟨rfl,p⟩|⟨_,t,b⟩
  · exact ⟨_,.inl ⟨rfl,p⟩,q⟩
  obtain ⟨_,w,z⟩ := b.split book q v
  exact ⟨_,.inr ⟨_,t,w⟩,z⟩

variable (pr : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Shadow.marked (l : MarkedBy e l₁ a) : MarkedBy d l₀ c := by
  refine ⟨book.scale.ord,book.scale.extends z₀',?_⟩
  intro i n m p
  obtain ⟨v,b⟩ := pr.spine.all i m
  obtain ⟨_,x⟩ := pr.raw.mark (pr.spine.ends b).2
  exact (pr.charge b x p).bound book (l.2.2 _ _ (pr.spine.ends b).2 x)

omit book z₀' in
theorem Shadow.higher (a : D i v) (h : Trace (lookup p₁) w v)
    (m : Register.Later w e) (l : ∀ z, Trace (lookup p₁) v z → z ≠ v → MarkAt l₁ z (zero A))
    (q : Trace (lookup p₀) i j) (k : i ≠ j) : MarkAt l₀ j (zero A) := by
  have t := q.inside (pr.spine.ends a).1 pr.vis.tree.inside
  obtain ⟨z,b⟩ := pr.spine.all j t
  have ne : z ≠ v := fun e => k (pr.spine.inj pr.vis.tree.ord (e.symm ▸ a) b)
  exact pr.no_debt b (l _ (pr.spine.up s pr.vis.tree pr.raw.tree a b q) ne)
    (fun _ r u => pr.spine.no_older s pr.vis.tree pr.raw.tree a h m q k r u)

theorem Shadow.exposed (a : D i v) (h : Exposed e p₁ l₁ v m)
    (k : MarkAt l₀ i n) : Exposed d p₀ l₀ i n := by
  obtain ⟨⟨_,q,t⟩,x,r,u⟩ := h
  have l := (at_zero pr.vis.tree.ord).resolve_left
    (fun e => SetTree.zero A _ (e.symm ▸ (pr.spine.ends a).1))
  obtain ⟨_,w⟩ := precedes pr.vis.size l
  exact ⟨⟨_,w,pr.spine.under_last s pr.vis.tree pr.raw.tree a t q w⟩,k,
    (pr.charge a x k).positive book z₀' (.inl r),fun _ l m => pr.higher s a t q u l m.symm⟩

theorem Shadow.hidden_work (a : D i v) (m : Register.Later w e)
    (r : Hidden D p₀ p₁ i w) (k : MarkAt l₀ i n)
    (l : ∀ z, Trace (lookup p₁) v z → MarkAt l₁ z (zero A)) :
    Exposed d p₀ l₀ i n := by
  have h := r.toward pr.spine a
  have t := (at_zero pr.vis.tree.ord).resolve_left
    (fun e => SetTree.zero A _ (e.symm ▸ (pr.spine.ends a).1))
  obtain ⟨_,q⟩ := precedes pr.vis.size t
  exact ⟨⟨_,q,pr.spine.under_last s pr.vis.tree pr.raw.tree a h m q⟩,k,
    (pr.charge a (l v (.refl _ _)) k).positive book z₀' (.inr ⟨_,m.1,r⟩),
    fun _ p q => pr.higher s a h m (fun z b _ => l z b) p q.symm⟩

#print axioms Shadow.hidden_work

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
