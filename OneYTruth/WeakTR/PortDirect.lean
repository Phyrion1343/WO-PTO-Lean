import OneYTruth.WeakTR.PortHeadPays

/-! What a bare direct root may actually issue, and the corresponding isolated arity. The main private case retains exactly d. -/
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
theorem Sealed.entry (p : Sealed t d r b w) (n : WordAt b d r b)
    (_c : Word (zero A) b w) (h : Accepted (Endorsed J) t d r b)
    (k : Tender (prior J d) d w j m y) :
    Le m d ∧ J m y := by
  rcases k with ⟨_,⟨a,t',r',u,v,q,i,l,rfl⟩,m₀⟩|⟨a,v⟩
  · obtain ⟨_,_,f,g,k⟩ := p
    rcases k.part.mp q with l'|l'
    · exact (private_outer _ _ _ (f.segment l'.1).2.2).elim
    obtain ⟨rfl,rfl,e⟩ := g.segment l'.1
    obtain ⟨rfl,rfl⟩ := pair_split (pair_split e).2
    exact ⟨.inr rfl,h _ _ _ ⟨.inr rfl,q.2.1,q.2.2,i⟩ _ l _ m₀⟩
  exact ⟨.inl (a.down n.left v.2.2.1),v.2.2.2.2.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Saves.rooted (h : Saves b (Diagram d p₀ f l₀)) : Rooted (lookup p₀) d := by
  obtain ⟨_,_,_,_,_,e,_,_,_,q,_⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj e
  intro i m k
  exact Classical.byContradiction fun n => k (q i m fun j y => n ⟨j,y⟩)

def Direct (w z : Obj A) :=
  ∃ n p f l, z = Diagram n p f l ∧ Frame n p f l ∧ Rooted (lookup p) n ∧
    lookup f (zero A) w ∧ ∀ i, mem i n → i ≠ zero A → ∃ x, Link f (tag₁ A) i x

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MakeA.direct (m : MakeA t b d r x y) (q : Saves b x) (n : WordAt b d r b) :
    ∃ w, Sealed t d r b w ∧ Word (zero A) b w ∧ Direct w y := by
  have a := m.compare q n
  obtain ⟨_,_,_,_,_,rfl,rfl,h,c⟩ := m
  obtain ⟨_,_,_,_,_,eq,eq',_,_,v⟩ := a
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain ⟨_,_,rfl,_⟩ := diagram_inj eq'
  have r₀ := q.rooted
  obtain ⟨_,_,_,_,_,eq,frm,k,_,_,u⟩ := q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  have tgt := h.2.2.1
  obtain ⟨_,y⟩ := tgt.word (frm.full.domain k)
  have w := ((c _ _ _ k y).resolve_right (fun l => l.1 rfl)).2
  obtain ⟨_,_,z⟩ := tgt.words.2 _ _ y
  exact ⟨_,w,w.ends z.finite,_,_,_,_,rfl,tgt,r₀,y,by rw [← v.links]; exact u⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Direct.issuer (p : Direct w (Diagram e p₀ f l₀)) (m : mem u e)
    (h : ∀ i x, ¬Link f i u x) (c : lookup f u w') : u = zero A ∧ w = w' := by
  obtain ⟨_,_,_,_,eq,frm,_,k,q⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  by_cases a : u = zero A
  · subst u
    exact ⟨rfl,frm.full.single k c⟩
  obtain ⟨_,v⟩ := q _ m a
  exact (h _ _ v).elim

#print axioms Sealed.entry
#print axioms MakeA.direct
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
