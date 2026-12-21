import OneYTruth.WeakTR.PortPacketOpen

/-! §4. The two assertions at each fixed external number of groups. -/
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

def Start (k : ℕ) (b w x : Obj A) :=
  ∃ c g t p f l, x = Diagram (slot A (length k)) p f l ∧ Formed k b c w g t p f l

def LockedAssertion (s : Source.Model true B) (A : Numbers B) (k : ℕ) :=
  ∀ {a : Obj A} {J : Class₂ A}, Directory s a J → ∀ b w x, mem b a →
    StandardHead b w → Start k b w x → ¬ Bad (LockedPlay J b) x

def OpenAssertion (s : Source.Model true B) (A : Numbers B) (k : ℕ) :=
  ∀ {a : Obj A} {J : Class₂ A}, Directory s a J → ∀ b w x, mem b a →
    Uniform (zero A) b (formal A) w → Start k b w x → J b x

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem start (k : ℕ) (u : mem (zero A) b) (v : Word (zero A) b w) (r : NoReal w) :
    ∃ x, Start k b w x := by
  obtain ⟨c,o,h⟩ := ordinal_next v.finish
  obtain ⟨g,q⟩ := uniform o (.inl (o.1 _ h.1 _ u)) (Addr (zero A))
  obtain ⟨t,y⟩ := uniform (numeral_ord A (A.raw.S A.raw.zero)) (.inl (z_one A)) (Addr (zero A))
  obtain ⟨p,l⟩ := codes 1 (Packets.parent A) (length k)
  obtain ⟨f,z⟩ := codes 0 (letter w g t) (length k)
  obtain ⟨m,r'⟩ := codes 0 (data A) (length k)
  refine ⟨_,c,g,t,p,f,m,rfl,u,o,⟨h.1,?_⟩,v,r,q,y,l,z,r'⟩
  intro i k
  exact h.2 _ k

theorem open_of_locked (k : ℕ) (locked : LockedAssertion s A k) : OpenAssertion s A k := by
  rintro a J bk b w x ba u ⟨c,g,t,p,f,l,rfl,cfg⟩
  obtain ⟨v,h⟩ := standard s u.1.finish cfg.pos
  obtain ⟨f',q⟩ := codes 0 (letter v g t) (length k)
  have cl := cfg.change h.locked.1 h.stop q
  have sv := cl.columns.saves h.locked (cl.frame s) cl.parent.rooted
  exact qualify_formal s bk ba cfg.pos sv (cl.make s u cfg.words)
    (locked bk _ _ _ ba h ⟨_,_,_,_,_,_,rfl,cl⟩)

theorem simple_of_locked (k : ℕ) (locked : LockedAssertion s A k) (bk : Directory s a J)
    (ba : mem b a) (h : StandardHead b w) (t : Start k b w x) :
    ¬Bad (SimplePlay J b) x := by
  have r := locked bk b w x ba h t
  obtain ⟨_,_,_,_,_,_,rfl,cfg⟩ := t
  have sv := cfg.columns.saves h.locked (cfg.frame s) cfg.parent.rooted
  exact fun p => r (focus_reduction s (bk.wide s) b _ sv ⟨_,_,_,_,rfl,cfg.ordMarks⟩ p)

#print axioms open_of_locked
#print axioms simple_of_locked

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
