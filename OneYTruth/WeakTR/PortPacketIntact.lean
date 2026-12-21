import OneYTruth.WeakTR.PortPacketBounds

/-! A transport preserving the complete prefix, starting at the actual owner. -/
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

variable {r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : Obj A}

structure Intact (D : Class₂ A) (p l q t r z : Obj A) : Prop where
  total : ∀ {i}, Le r i → Le i z → ∃ v, D i v
  order : ∀ {i j v w}, D i v → D j w → mem i j → mem v w
  next : ∀ {i j v w}, D i v → D j w → Register.Later i j → Register.Later v w
  edge : ∀ {i j v w}, D i v → D j w → Span r z i → lookup p i j → lookup q v w
  mark : ∀ {i v k}, D i v → Span r z i → lookup l i (pair k (zero A)) →
    lookup t v (pair k (zero A))

variable (pr₀ : Intact D p₀ l₀ p₁ l₁ r z)
include pr₀

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Intact.nap (o : IsOrd z) (h : Nap p₀ l₀ r k₀ i)
    (l : Le i z) (root : D r r₀) (top₀ : D i r₁) (u : Single D) :
    Nap p₁ l₁ r₀ k₀ r₁ := by
  induction k₀ generalizing i r₁ with
  | zero =>
    have eq : i = r := h
    subst i
    exact u top₀ root
  | succ n ih =>
    obtain ⟨a,b,c,j,ab,bc,ci,q,t,g,m,k,p⟩ := h
    have nc := l.down o ci.1
    have nb := o.1 _ nc _ bc.1
    have na := o.1 _ nb _ ab.1
    have ra := j.start (member_ord o na)
    have rb := ra.up (member_ord o nb) ab.1
    have rc := (member_ord o nc).1 _ bc.1 _ rb
    have ri := (l.ord o).1 _ ci.1 _ rc
    obtain ⟨_,xa⟩ := pr₀.total ra (.inl na)
    obtain ⟨_,xb⟩ := pr₀.total (.inl rb) (.inl nb)
    obtain ⟨_,xc⟩ := pr₀.total (.inl rc) (.inl nc)
    have sb : Span r z b := ⟨rb,.inl nb⟩
    have sc : Span r z c := ⟨rc,.inl nc⟩
    have si : Span r z i := ⟨ri,l⟩
    exact ⟨_,_,_,ih j (.inl na) xa,pr₀.next xa xb ab,pr₀.next xb xc bc,pr₀.next xc top₀ ci,
      pr₀.edge xb root sb q,pr₀.edge xc xb sc t,pr₀.edge top₀ xc si g,
      pr₀.mark xb sb m,pr₀.mark xc sc k,pr₀.mark top₀ si p⟩

theorem Intact.interval (o : IsOrd z) (h : Nap p₀ l₀ r k₀ i)
    (l : Le i z) (root : D r r₀) (top₀ : D i r₁) (u : Single D) (ord₀ : IsOrd r₀) (q : Span r₀ r₁ v) :
    ∃ j, Span r i j ∧ D j v := by
  induction k₀ generalizing i r₁ with
  | zero =>
    have eq : i = r := h
    subst i
    obtain rfl := u root top₀
    exact (opposite ord₀ q.2 q.1).elim
  | succ n ih =>
    obtain ⟨a,b,c,j,ab,bc,ci,_⟩ := h
    have nc := l.down o ci.1
    have nb := o.1 _ nc _ bc.1
    have na := o.1 _ nb _ ab.1
    have ra := j.start (member_ord o na)
    have rb := ra.up (member_ord o nb) ab.1
    have rc := (member_ord o nc).1 _ bc.1 _ rb
    have ri := (l.ord o).1 _ ci.1 _ rc
    obtain ⟨_,xa⟩ := pr₀.total ra (.inl na)
    obtain ⟨_,xb⟩ := pr₀.total (.inl rb) (.inl nb)
    obtain ⟨_,xc⟩ := pr₀.total (.inl rc) (.inl nc)
    have oi := l.ord o
    have bi := oi.1 _ ci.1 _ bc.1
    have ai := oi.1 _ bi _ ab.1
    rcases q.2 with m|rfl
    · rcases (pr₀.next xc top₀ ci).2 _ m with m|rfl
      · rcases (pr₀.next xb xc bc).2 _ m with m|rfl
        · obtain ⟨_,e,w⟩ := ih j (.inl na) xa ⟨q.1,(pr₀.next xa xb ab).2 _ m⟩
          exact ⟨_,⟨e.1,.inl (e.2.up oi ai)⟩,w⟩
        exact ⟨_,⟨rb,.inl bi⟩,xb⟩
      exact ⟨_,⟨rc,.inl ci.1⟩,xc⟩
    exact ⟨_,⟨ri,.inr rfl⟩,top₀⟩
end

#print axioms Intact.interval

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
