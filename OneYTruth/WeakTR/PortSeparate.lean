import OneYTruth.WeakTR.PortFocusCharge

/-! Disjoint concatenation at a true root. The second forest keeps its marks and has no address or parent in the first. -/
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


structure Separate (D : Class₂ A) (u d p f l e q w t : Obj A) : Prop where
  suffix : Suffix D u d e
  spine : Spine D d p e q
  label : ∀ {i v z}, D i v → lookup l i z → lookup t v z
  word : ∀ {i v x y}, D i v → lookup f i x → lookup w v y → Transport Eq D x y

def SumOf (x y z : Obj A) :=
  ∃ u p f l d r w t e q g h b,
    x = Diagram u p f l ∧ y = Diagram d r w t ∧ z = Diagram e q g h ∧
    Frame u p f l ∧ Frame d r w t ∧ Frame e q g h ∧ Le u e ∧
    Preserved p f l u q g h ∧ Separate (Image b (zero A)) u d r w t e q g h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Separate.columns (p : Separate D u d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁) :
    Columns D d f l₀ e f' l₁ := by
  refine ⟨p.spine.single,fun x => p.spine.ends x,p.spine.all,fun t x y => p.word t x y,?_⟩
  rintro _ _ k r ⟨_,t⟩
  obtain ⟨_,_,m⟩ := src.mark (p.spine.ends r).1
  obtain rfl := (pair_split (raw.data.single t (p.label r m))).1
  exact ⟨_,m⟩

theorem Separate.sum (p : Separate D u d p₀ f l₀ e p₁ f' l₁)
    (left : Frame u p₂ W₀ l₂) (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (pos : Le u e) (q : Preserved p₂ W₀ l₂ u p₁ f' l₁) :
    SumOf (Diagram u p₂ W₀ l₂) (Diagram d p₀ f l₀) (Diagram e p₁ f' l₁) := by
  obtain ⟨_,rfl⟩ := code_row s p.spine.low p.spine.single src.size (fun _ _ a => (p.spine.ends a).1)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,left,src,raw,pos,q,p⟩

theorem Detached.sum (q : Detached p₀ f l₀ u z y)
    (root : RootAt p₀ u) (n : Framed y) (raw : Framed z)
    (a : Erase p₀ f l₀ u x) (b : Framed x) : SumOf x y z := by
  obtain ⟨_,_,_,_,_,_,_,_,g,rfl,rfl,c,h,m,t,w⟩ := q
  obtain ⟨_,_,_,rfl,p,r,k⟩ := a
  have v := offset_suffix s c
  have l := Framed.unpack.mp n
  refine Separate.sum s (D:=Offset g) ?_ (Framed.unpack.mp b) l (Framed.unpack.mp raw)
    c.start (h.from_erase p r k)
  refine ⟨v,⟨v.low,v.single,fun p => v.into p,v.total,fun a b => v.lt a b,?_⟩,
    fun a b => (Exact.get t).mpr ⟨(v.into a).2,.inr ⟨_,a,b⟩⟩,fun a b c => w _ _ _ _ a b c⟩
  intro i j z h'
  rw [Encodes.eq m]
  constructor
  · rintro (⟨m,_⟩|⟨_,p,q⟩)
    · exact (v.lower h' m).elim
    obtain rfl := v.injective l.tree.ord h' p
    exact q.resolve_left (fun c => root _ c.2)
  exact fun y => .inr ⟨_,h',.inr y⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SumOf.nil_right (q : SumOf x (Diagram (zero A) p₀ f l₀) z) : z = x := by
  obtain ⟨u,p,f,l,d,q,w,t,e,r,g,h,k,rfl,eq,rfl,a,_,b,n,c,y⟩ := q
  obtain ⟨rfl,_,_,_⟩ := diagram_inj eq
  have he : e = u := by
    rcases n with t|t
    · obtain ⟨_,m⟩ := (y.suffix.cover _ t).resolve_left (SetTree.irrefl _)
      exact (SetTree.zero A _ (y.suffix.into m).1).elim
    exact t.symm
  subst e
  have uniq {f g} (x : Entries f u) (y : Entries g u)
      (t : ∀ {i v}, mem i u → (lookup f i v ↔ lookup g i v)) : f = g := by
    apply SetTree.ext
    intro z
    rw [x z,y z]
    exact exists_congr fun i => exists_congr fun v => and_congr_right fun _ =>
      and_congr_right fun p => t p
  rw [uniq b.edges a.edges c.parent,uniq b.full.1 a.full.1 c.word,uniq b.data.1 a.data.1 c.label]

#print axioms SumOf.nil_right
#print axioms Detached.sum

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
