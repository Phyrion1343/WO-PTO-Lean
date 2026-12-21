import OneYTruth.WeakTR.PortTwinTail

/-! Copying an isolated word commutes with renaming its real addresses, also when its cut positions undergo the same heat lift on both sides. -/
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


variable {E U₀ : Class₂ A} {x₀ y₀ : Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.square
    (up : Transport Eq D f f') (left : Transport U₀ K f w)
    (right : Transport U₀ L f' w') (lo : OnLetters D f) (le : OnLetters K f)
    (hi : OnLetters L f') (s₀ : Single E)
    (comm : ∀ a b i x y z, mem (triple a b (Addr i)) f →
      D i x → K i y → L x z → E y z) : Transport Eq E w w' := by
  have tr {a b x p q r} (m : mem (triple a b x) f) (t : ChangeLetter D x p)
      (u : ChangeLetter K x q) (v : ChangeLetter L p r) : ChangeLetter E q r := by
    rcases t with ⟨i,j,rfl,rfl,h⟩|⟨h,rfl⟩
    · obtain ⟨_,g,rfl⟩ := u.real
      obtain ⟨_,z,rfl⟩ := v.real
      exact .inl ⟨_,_,rfl,rfl,comm _ _ _ _ _ _ m h g z⟩
    rw [u.off h,v.off h]
    exact .inr ⟨h,rfl⟩
  intro z
  constructor
  · intro l
    obtain ⟨_,m,_,_,_,_,_,_,rfl,rfl,h,k,v⟩ := (right _).mp l
    obtain ⟨a,b,x,n,rfl,rfl,t⟩ := up.spec.mp m
    obtain ⟨_,u⟩ := le.full n
    exact ⟨_,left.spec.mpr ⟨_,_,_,n,h,k,u⟩,_,_,_,_,_,_,rfl,rfl,rfl,rfl,tr n t u v⟩
  rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,y⟩
  obtain ⟨_,_,_,n,h,k,u⟩ := left.spec.mp m
  obtain ⟨_,t⟩ := lo.full n
  have v := up.spec.mpr ⟨_,_,_,n,rfl,rfl,t⟩
  obtain ⟨_,z⟩ := hi.full v
  rw [y.single (tr n t u z) s₀]
  exact right.spec.mpr ⟨_,_,_,v,h,k,z⟩

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win

variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Columns D d f l₀ d' f' l₁)
include src raw col

omit [Nonempty R] in
theorem Twin.shift (last : Le u d) (last' : Le u' d')
    (a₀ : Le k a) (l : Le i u) (r : Le j u') (b : D i j)
    (p : lookup f i x₀) (q : lookup f' j y₀)
    (v : Transport U₀ (Image h k) x₀ w) (w₀ : Transport U₀ (Image h' k) y₀ w') :
    Transport Eq (Twin D g g') w w' := by
  refine Transport.square (col.word b p q) v w₀ (col.on src p) ?_ ?_
    (Twin.single sm lg win) (fun _ _ _ _ _ _ _ d t z => Twin.copy s sm lg win d t z)
  · intro c e y z
    obtain ⟨_,_,t⟩ := src.words.2 _ _ p
    have m : Link f e i y := ⟨_,p,_,_,z,(t.limits z).2.1,.inr rfl⟩
    exact sm.full a₀ (l.down (last.ord src.tree.ord) (src.prior _ _ _ m).2)
  intro c e y z
  obtain ⟨_,_,t⟩ := raw.words.2 _ _ q
  have m : Link f' e j y := ⟨_,q,_,_,z,(t.limits z).2.1,.inr rfl⟩
  exact lg.full a₀ (r.down (last'.ord raw.tree.ord) (raw.prior _ _ _ m).2)

#print axioms Twin.shift

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
