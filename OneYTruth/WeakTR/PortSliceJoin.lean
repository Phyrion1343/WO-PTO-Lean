import OneYTruth.WeakTR.PortPackA

/-! Keeping the absolute right-hand end of a joined word preserves both cuts of every private segment. -/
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
theorem Join.assoc (p : Join f g w) (q : Join w h z) (r : Join g h v) :
    Join f v z := by
  intro y
  rw [q,p,r,or_assoc]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.assoc' (p : Join g h v) (q : Join f v z) (r : Join f g w) :
    Join w h z := by
  intro y
  rw [q,p,r,or_assoc]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllPrivate.joined (p : AllPrivate g) (q : AllPrivate h) (v : Join g h z) :
    AllPrivate z := fun i x t => (v.read.mp t).elim (p i x) (q i x)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Uniform.priv (k : Uniform d e (privateName t r) g) : AllPrivate g :=
  fun _ _ a => ⟨_,_,uniform_letter k a⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllPrivate.crop (p : AllPrivate g) (k : Restrict g a b v) (q : Word d e g)
    (o : IsOrd b) : AllPrivate v := fun _ _ t => p _ _ ((k.at_pos q o).mp t).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.rightCut (p : Join f g h) (l : Word a d f) (n : Le d m)
    (q : Restrict g m e v) : Restrict h m e v := by
  intro z
  rw [q]
  refine ⟨fun ⟨_,k,y⟩ => ⟨_,(p _).mpr (.inr k),y⟩,?_⟩
  rintro ⟨_,b,_,_,_,_,_,rfl,rfl,i⟩
  rcases (p _).mp b with b|b
  · exact (opposite l.finish (i.2.1.1.chain (l.limits b).2.2 l.finish)
      (n.up (i.2.1.1.ord ((l.limits b).2.2.ord l.finish))
        (i.1.2.1.up (i.2.1.1.ord ((l.limits b).2.2.ord l.finish)) i.2.2))).elim
  exact ⟨_,b,_,_,_,_,_,rfl,rfl,i⟩

theorem Join.leftCut (p : Join f g h) (l : Word a d f) (r : Word d e g)
    (c : Word a e h) (start₀ : Le a m) (n : Le m d) (q : Restrict f m d v)
    (w₀ : Word m d v) (j : Join v g w) (w₁ : Word m e w) : Restrict h m e w := by
  obtain ⟨w',u,t⟩ := restrict s c start₀ w₁.order (.inr rfl)
  suffices w = w' by rw [this]; exact t
  apply w₁.eq_of_inclusion u
  intro z k
  rcases (j _).mp k with h₀|h₀
  · obtain ⟨_,_,_,rfl,_⟩ := w₀.bounded _ h₀
    obtain ⟨_,_,l',a₀,b₀,m₀⟩ := q.spec.mp h₀
    have r' := (l.limits l').2.2
    have eq := b₀.1.same (b₀.greatest (.inr rfl) r') (r'.ord l.finish)
    exact t.spec.mpr ⟨_,_,(p _).mpr (.inl l'),a₀,
      ⟨b₀.1,b₀.2.1.chain r.order r.finish,.inl eq⟩,m₀⟩
  obtain ⟨_,_,_,rfl,b₀,m₀,e₀⟩ := r.bounded _ h₀
  exact Restrict.contains t ((p _).mpr (.inr h₀))
    (n.chain b₀ (member_ord (e₀.ord r.finish) m₀)) m₀ e₀

#print axioms Join.leftCut

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
