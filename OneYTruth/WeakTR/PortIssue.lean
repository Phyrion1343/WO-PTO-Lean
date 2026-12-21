import OneYTruth.WeakTR.PortShortest

/-! §3.2, (6)–(7). Select a bad successor with the original survey of seams. Record the unreduced good state and the exact predecessor of the first seam. -/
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

def Issued (K D : Class₂ A) (f u x j h y m h' z : Obj A) :=
  ∃ n n', ListAt f u x j n h ∧ D h y ∧ Bad K y ∧
      lookup h (tag₁ A) m ∧ CutAt f u x j m ∧ Register.Later n' n ∧
      Tail h h' ∧ ListAt f u x j n' h' ∧ D h' z ∧ ¬Bad K z

variable (c₀ : Frozen K J b scene top good lib)
include c₀

theorem issue_first (k : WRel K) (r : WRel D) (l : Leads K D f u x j a)
    (del : ¬ Leads K D f u x j (zero A))
    (o : IsOrd b) (p : Le j b) (t₀ : mem (tag₁ A) j)
    (realize : ∀ n h, ListAt f u x j n h → ∃ y, D h y ∧ mem y scene) :
    ∃ h y m h' z, Issued K D f u x j h y m h' z ∧
      mem z good ∧ WordAt b (tag₁ A) m b ∧ Candidate b good lib m b (replyA m z) := by
  obtain ⟨n,h,y,m,n',h',v,d,w,q,i,j',z,u',g⟩ := shortest s k r l del
  obtain ⟨y',r',v'⟩ := realize n' h' u'
  have a₀ := g _ r'
  have b₀ := (c₀.states y').mpr ⟨v',fun p => a₀ ((c₀.agrees _ v').mpr p)⟩
  have c := p.down o i.1
  have j₀ := p.ord o
  have l₀ := first_le (member_ord j₀ i.1)
    (i.2.1.resolve_left (fun e => SetTree.irrefl _ (e ▸ t₀)))
  exact ⟨_,_,_,_,_,⟨_,_,v,d,w,q,i,j',z,u',r',a₀⟩,b₀,⟨o,z_one A,l₀,.inl c,.inr rfl⟩,
    .inl ⟨c,rfl,y',b₀,rfl⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Issued.lookup_root (h₀ : Issued K D f u x j h y m h' z)
    (w : WordAt b d r e) (v₀ : Slice d r e i v j) (k : Le j r) (q : Le i m)
    (a₀ : Archive b good lib t) (z₀ : mem z good) :
    lookup t (triple i v j) (replyA m z) ∧ Answer b d r e i m b := by
  obtain ⟨_,_,_,_,_,_,v',_⟩ := h₀
  obtain ⟨_,l,u,_⟩ := v'.successor (k.ord w.pivot)
  have g := (c₀.states z).mp z₀
  exact pay_root c₀ a₀ w v₀ k q l u g.1 g.2

#print axioms issue_first
#print axioms Issued.lookup_root
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
