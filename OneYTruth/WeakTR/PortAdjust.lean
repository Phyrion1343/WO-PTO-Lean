import OneYTruth.WeakTR.PortSplitBook

/-! The label graph for a projected split uses a single fixed history for all copies of the split owner. -/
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


def Adjust (D : Class₂ A) (key out top h x g l j t v z : Obj A) :=
  ∃ k i, lookup g (pair k i) v ∧ ((i ≠ x ∧ lookup l i z) ∨
    (i = x ∧ ∃ w m r, D v w ∧ MarkAt t w m ∧ Register.Mark key out top h m r ∧ z = pair j r))

theorem adjust_low (p : WRel D) (key out top W₂ x g l₀ j l₃ : Obj A) :
    WRel (Adjust D key out top W₂ x g l₀ j l₃) := by
  intro X Γ v z v₀ z₀
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((Expr.const _ g).entry ((h1.comp (m2.ground B)).pair h2) (v₀.comp ((m1.trans m2).ground B))))
      (Defined.or (Defined.and ((Defined.arithmetic s (h2.eq (Expr.const _ x)))).neg
          (Defined.arithmetic s ((Expr.const _ l₀).entry h2 (z₀.comp ((m1.trans m2).ground B)))))
        (Defined.and (Defined.arithmetic s (h2.eq (Expr.const _ x)))
          (by
            refine exObj s ?_
            intro X3 C3 π3 m3 v3 h3
            refine exObj s ?_
            intro X4 C4 π4 m4 v4 h4
            refine exObj s ?_
            intro X5 C5 π5 m5 v5 h5
            exact (Defined.and (p (v₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h3.comp ((m4.trans m5).ground B)))
              (Defined.and (markAt_def s (Expr.const _ l₃) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)))
              (Defined.and (Register.mark_def s key out top (Expr.const _ W₂) (h4.comp (m5.ground B)) h5)
              (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((Expr.const _ j).pair h5)))))))))))

variable (book : Register.Ledger J K scene base key t top out c)
    (sm : AddressMap x d a b g e h) (lg : AddressMap x' d' a b' g' e' h')
    (win : BlockMap D x d x' d') (src : Frame d p₀ f l₀)
    (lab : SiblingData l₁ g' x' m e' l₃)
include book sm lg win src lab

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem adjust_single (W₂ j : Obj A) :
    Single (Adjust (Twin D g g') key out top W₂ x g l₀ j l₃) := by
  rintro v y z ⟨_,_,p,r⟩ ⟨_,_,p',t⟩
  obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order p p')
  rcases r with ⟨n,m⟩|⟨n,_,_,_,a,b,c,rfl⟩ <;> rcases t with ⟨n',m'⟩|⟨n',_,_,_,a',b',c',rfl⟩
  · exact src.data.single m m'
  · exact (n n').elim
  · exact (n' n).elim
  obtain rfl := Twin.single sm lg win a a'
  obtain rfl := same_mark lab.1 b b'
  rw [book_unique book c c']

variable (raw : Frame d' p₁ f' l₁)
    (tag : lookup l₁ x' (pair j m))
    (dec : ∀ k, mem k m → ∃ r, Register.Mark key out top W₂ k r)
include raw tag dec

theorem adjust_graph :
    ∃ l, Total l e ∧ Exact (Adjust (Twin D g g') key out top W₂ x g l₀ j l₃) e l := by
  have tot : MapOn (Adjust (Twin D g g') key out top W₂ x g l₀ j l₃) e := by
    intro v n
    obtain ⟨w,r⟩ := Twin.all sm lg win v n
    obtain ⟨k,i,y,p,q,t⟩ := r
    have lit : ∃ z, Adjust (Twin D g g') key out top W₂ x g l₀ j l₃ v z := by
      by_cases h : i = x
      · subst i
        obtain rfl := win.single t win.cut
        obtain ⟨_,_,m,b⟩ := (lab.at_tile s lg (lg.origin s q) raw.data.single tag).resolve_left
          (fun z => z.1 rfl)
        obtain ⟨_,r⟩ := dec _ m
        exact ⟨_,_,_,p,.inr ⟨rfl,w,_,_,⟨_,_,_,p,q,t⟩,⟨_,b⟩,r,rfl⟩⟩
      obtain ⟨_,b⟩ := (src.data.2 _ (sm.coordinates p).2.1).exists
      exact ⟨_,_,_,p,.inl ⟨h,b⟩⟩
    obtain ⟨_,b⟩ := lit
    exact ⟨_,b,fun _ r => adjust_single book sm lg win src lab W₂ j r b⟩
  obtain ⟨_,_,l⟩ := graph s (adjust_low s (twin_low s win.low g g') key out top W₂ x g l₀ j l₃)
    (finite_num s sm.size) tot
  exact ⟨_,l.total tot,l⟩

#print axioms adjust_graph

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
