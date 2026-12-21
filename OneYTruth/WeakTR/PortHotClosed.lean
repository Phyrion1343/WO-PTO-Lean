import OneYTruth.WeakTR.PortTwinHot

/-! The heated forest has no references outside its domain. Its first copy is unchanged. -/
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
theorem OnLetters.transported {E : Class₂ A}
    (l : Transport K D y z) (v : ∀ i j, D i j → ∃ w, E j w) : OnLetters E z := by
  intro a b j q
  obtain ⟨_,_,_,_,_,_,⟨_,_,rfl,e,t⟩|⟨n,r⟩⟩ := l.spec.mp q
  · obtain rfl := (pair_split e).2
    exact v _ _ t
  exact (n _ r.symm).elim

variable (r₀ : AddressMap x u a b g e h)
include r₀

omit [Nonempty R] in
theorem hot_preserved (o : Preorder (lookup p₀) d) (q : mem u d)
    (z₀ : Edges p₀ g x u p₁) (z₁ : HotWords f l₀ c g h x e f') (z₂ : Labels t₀ g e t₁) :
    Preserved p₀ f t₀ u p₁ f' t₁ := by
  constructor
  · intro i v m
    rw [Encodes.eq z₀]
    exact bottom_initial_iff s r₀ o q m
  · intro i v m
    rw [z₁.get r₀ (r₀.initial s m)]
    exact ⟨fun q => q.elim And.right (fun g => (SetTree.irrefl _ g.1).elim),
      fun h => .inl ⟨rfl,h⟩⟩
  · intro i v m
    exact label_at r₀ z₂ (r₀.initial s m)


omit [Nonempty R] in
theorem AddressMap.target (p : Image h k i v) : mem v e := by
  obtain ⟨_,t,⟨_,rfl⟩|⟨_,l⟩⟩ := (r₀.eq _ _ _).mp p
  · exact (r₀.pos.onto _).mpr ⟨_,r₀.initial s t⟩
  exact (r₀.pos.onto _).mpr ⟨_,l⟩

omit [Nonempty R] in
theorem HotWords.closed (src : Frame d p₀ f l₀) (last : mem u d)
    (tot : ∀ j, mem j e → ∃ w, D j w)
    (p : HotWords f l₀ c g h x e W₀) (q : lookup W₀ v z) : OnLetters D z := by
  have aux (k : Obj A) (i j : Obj A) (t : Image h k i j) : ∃ w, D j w :=
    tot j (r₀.target s t)
  obtain ⟨_,_,_,b,l⟩ := (Exact.get p).mp q
  rcases l with ⟨_,r⟩|⟨_,⟨_,_,_,_,_,t,_,h⟩|⟨_,_,_,⟨_,_,_,_,_,_,_,_,_,_,_,m⟩|⟨_,m⟩⟩⟩
  · intro a j y t
    obtain ⟨_,_,w⟩ := src.words.2 _ _ r
    have g := (src.prior _ _ _ ⟨_,r,_,_,t,(w.limits t).2.1,.inr rfl⟩).2
    exact tot _ ((r₀.pos.onto _).mpr ⟨_,r₀.initial s
      ((member_ord src.tree.ord last).1 _ (r₀.coordinates b).2.1 _ g)⟩)
  · intro a j y r
    obtain rfl := (pair_split (triple_inj ((h _).mp r)).2.2).2
    exact aux _ _ _ t
  · exact OnLetters.transported m (aux _)
  exact OnLetters.transported m (aux _)

#print axioms HotWords.closed
#print axioms hot_preserved

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
