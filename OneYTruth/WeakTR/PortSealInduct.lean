import OneYTruth.WeakTR.PortSealDef

/-! The simultaneous induction of §3.1 runs over actual slice replies, with lower arities read from the fixed book. -/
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

namespace Seal
open Lengths
variable {m r m' r' e' i' j' k' a' b' : Obj A} {α β γ δ : X → Obj A}

def Counter (b : Obj A) (S : Obj A → Prop) (x : Obj A) :=
  ∃ d r e, x = triple d r e ∧ WordAt b d r e ∧ ¬S x

theorem counter_def (b : Obj A) (u : Wide S) : Wide (Counter b S) := by
  intro X Γ x y
  refine exObj s ?_
  intro Y Δ π m d l
  refine exObj s ?_
  intro Z Θ ρ n r f
  refine exObj s ?_
  intro T Ξ σ k e h
  let t := n.trans k
  let z := y.comp ((m.trans t).ground B)
  let a := l.comp (t.ground B)
  let c := f.comp (k.ground B)
  exact (Defined.arithmetic s (z.eq (a.pair (c.pair h)))).and
    ((word_def s b a c h).and (u z).neg)

theorem induction (b : Obj A) (low : Wide S)
    (step : ∀ d r e, WordAt b d r e →
      (∀ m r' e', Answer b d r e m r' e' → S (triple m r' e')) → S (triple d r e))
    (d r e : Obj A) (w : WordAt b d r e) : S (triple d r e) := by
  by_contra u
  obtain ⟨i,j,z,o,c⟩ := w.measured s
  have start : Counter b S (triple d r e) := ⟨_,_,_,rfl,w,u⟩
  obtain ⟨_,a,g,⟨d₀,r₀,e₀,rfl,h,n⟩,k,_,_,m⟩ :=
    lex_min s (S:=Counter b S) (D:=Cost) (counter_def s (S:=S) b low) (cost_def s A)
      ⟨_,_,_,start,cost_iff.mpr z,o,c⟩
  apply n
  apply step _ _ _ h
  intro y v t l
  by_contra f
  have p := h.reply l
  obtain ⟨i',j',z',_,w⟩ := p.measured s
  have y₀ : Counter b S (triple y v t) := ⟨_,_,_,rfl,p,f⟩
  exact m _ _ _ y₀ (cost_iff.mpr z') w (h.descend s l (cost_iff.mp k) z')

/- The first operation reads a star and retains exactly k of the old
positions. Clipping works on the original cut r even if the real prefix
has already covered every R. -/
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem clip_exists (o : IsOrd r) (v : IsOrd k) (p : Le m k) :
    ∃ r', Clip r m k r' ∧ Le m r' ∧ Le r' k := by
  rcases SetTree.Build.compare _ _ o (p.ord v) with u|rfl|u
  · exact ⟨_,.inl ⟨.inl u,rfl⟩,.inr rfl,p⟩
  · exact ⟨_,.inl ⟨.inr rfl,rfl⟩,.inr rfl,p⟩
  rcases SetTree.Build.compare _ _ o v with w|rfl|w
  · exact ⟨_,.inr (.inl ⟨.inl u,.inl w,rfl⟩),.inl u,.inl w⟩
  · exact ⟨_,.inr (.inr ⟨.inr rfl,rfl⟩),p,.inr rfl⟩
  exact ⟨_,.inr (.inr ⟨.inl w,rfl⟩),p,.inr rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Clip.exact (o : IsOrd r) (p : Clip r m k r') (l : Span m k i) :
    Le i r' ↔ Le i r := by
  rcases p with ⟨a,e₀⟩|⟨_,_,e₀⟩|⟨v,e₀⟩ <;> rw [e₀]
  · have h : ¬Le i m := by
      rintro (h|rfl)
      · exact (SetTree.strict _ ((SetTree.direct_below l.1).trans (SetTree.direct_below h))).elim
      exact SetTree.irrefl _ l.1
    exact iff_of_false h (fun w => SetTree.irrefl _ (w.down o (a.up (w.ord o) l.1)))
  exact iff_of_true l.2 (l.2.chain v o)
#print axioms induction
#print axioms Clip.exact
end Seal
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
