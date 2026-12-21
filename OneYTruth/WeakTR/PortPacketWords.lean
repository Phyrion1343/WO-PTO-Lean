import OneYTruth.WeakTR.PortPacketEdges

/-! At the initial position all genuine positive addresses lead to the root. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

structure Columns (d f w c : Obj A) : Prop where
  total : Total f d
  root : lookup f (zero A) w
  word : ∃ b, Word (zero A) b w
  stop : NoReal w
  rest : ∀ i v, lookup f i v → i ≠ zero A →
    ∃ j, Uniform (zero A) j (Addr (zero A)) v ∧ mem (zero A) j ∧ Le j c

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem filled (t : Total f d) (u : lookup f i v)
    (r : Uniform (zero A) b (Addr x) v) : Owned f i x b := by
  intro j z
  constructor
  · rintro ⟨_,h,q⟩
    obtain rfl := t.single h u
    have k := (pair_split (uniform_letter r q)).2
    obtain ⟨_,_,a⟩ := q
    exact ⟨r.1.span a,k⟩
  rintro ⟨l,rfl⟩
  exact ⟨_,u,_,_,r.2 _ l⟩

variable (cl : Columns d f w c)
include cl

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.words : HasWords f d := by
  refine ⟨fun _ _ _ u v => cl.total.single u v,?_⟩
  intro i v u
  refine ⟨cl.total.domain u,?_⟩
  by_cases h : i = zero A
  · subst i
    obtain rfl := cl.total.single u cl.root
    exact cl.word
  obtain ⟨_,r,_⟩ := cl.rest _ _ u h
  exact ⟨_,r.1⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.first (n : mem i d) (h : i ≠ zero A) :
    ∃ x, Link f (tag₁ A) i x := by
  obtain ⟨_,u⟩ := (cl.total.2 _ n).exists
  obtain ⟨_,r,k,_⟩ := cl.rest _ _ u h
  exact ⟨_,(filled cl.total u r _ _).mpr ⟨⟨z_one A,first_le r.1.finish k⟩,rfl⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.edge (o : IsOrd d) (a : IsOrd c) (p : Link f j i y) :
    mem i d ∧ mem (zero A) i ∧ y = zero A ∧ Le j c ∧ Meets f j i y := by
  obtain ⟨v,u,q⟩ := p
  have n := cl.total.domain u
  have h : i ≠ zero A := by
    rintro rfl
    obtain rfl := cl.total.single u cl.root
    exact cl.stop _ _ q
  obtain ⟨_,r,_,l⟩ := cl.rest _ _ u h
  obtain ⟨t,rfl⟩ := (filled cl.total u r _ _).mp ⟨_,u,q⟩
  refine ⟨n,(at_zero (member_ord o n)).resolve_left (Ne.symm h),rfl,
    Le.chain t.2 l a,?_⟩
  intro b k m
  exact .edge ((filled cl.total u r _ _).mpr ⟨⟨k,.inl (Le.down t.2 r.1.finish m)⟩,rfl⟩)

omit cl [Nonempty N] [Nonempty R] in
theorem make_frame (ep : Edges k₀ p₀) (cl : Columns (slot A k₀) f w c)
    (o : IsOrd c) (marks : Total l₀ (slot A k₀)) (root : Capacity f l₀ (zero A) c)
    (pts : ∀ i, mem i (slot A k₀) → Point (lookup p₀) (slot A k₀) f l₀ i) :
    Frame (slot A k₀) p₀ f l₀ := by
  have T := ep.preorder s
  refine ⟨full _ _,ep.entries,T,cl.total,marks,cl.words,?_,?_,?_,?_,pts⟩
  · intro i y j p
    obtain ⟨n,m,rfl,_⟩ := cl.edge T.ord o p
    exact ⟨n,m⟩
  · exact fun _ _ _ p => (cl.edge T.ord o p).2.2.2.2
  · intro i y j p
    obtain ⟨n,_,rfl,_⟩ := cl.edge T.ord o p
    exact ep.trace n
  intro i y j p
  obtain ⟨_,_,rfl,l,_⟩ := cl.edge T.ord o p
  exact ⟨_,root,l⟩

#print axioms make_frame

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
