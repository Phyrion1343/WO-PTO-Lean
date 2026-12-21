import OneYTruth.WeakTR.PortLiteral

/-! A direct issue produces an independent suffix. All roots take the same outside parent and all positive addresses remain internal. -/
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


def Detached (p f l u y z : Obj A) :=
  ∃ e r v m d q w t g, y = Diagram e r v m ∧ z = Diagram d q w t ∧
    SumScale u d g e ∧ Preserved p f l u r v m ∧
    GraftEdges p q u g r ∧ GraftData l t u g e m ∧
    ∀ i j x a, Offset g i j → lookup w i x → lookup v j a → Transport Eq (Offset g) x a

variable (add₀ : SumScale u d g e)
include add₀

omit [Nonempty N] [Nonempty R] in
theorem graft_preserved (pe : GraftEdges p₀ p₁ u g p₂) (pl : GraftData l₀ l₁ u g e l₂)
    (pw : GraftWords f f' u g a h e W₀) : Preserved p₀ f l₀ u p₂ W₀ l₂ := by
  have t := offset_suffix s add₀
  constructor
  · intro i v k
    rw [Encodes.eq pe]
    exact ⟨fun l => (l.resolve_right (fun ⟨_,m,_⟩ => t.lower m k)).2,
      fun l => .inl ⟨k,l⟩⟩
  · intro i v k
    rw [Exact.get pw]
    exact ⟨fun l => (l.2.resolve_right (fun ⟨_,_,m,_⟩ => t.lower m k)).2,
      fun l => ⟨add₀.start.down add₀.ord k,.inl ⟨k,l⟩⟩⟩
  intro i v k
  rw [Exact.get pl]
  exact ⟨fun l => (l.2.resolve_right (fun ⟨_,m,_⟩ => t.lower m k)).2,
    fun l => ⟨add₀.start.down add₀.ord k,.inl ⟨k,l⟩⟩⟩

omit [Nonempty N] [Nonempty R] in
theorem graft_parent (ord : IsOrd d) (pe : GraftEdges p₀ p₁ u g p₂) (q : Offset g i j) :
    lookup p₂ j v ↔ (RootAt p₁ i ∧ lookup p₀ u v) ∨
      ∃ k, lookup p₁ i k ∧ Offset g k v := by
  have t := offset_suffix s add₀
  rw [Encodes.eq pe]
  constructor
  · rintro (⟨l,_⟩|⟨_,k,r⟩)
    · exact (t.lower q l).elim
    obtain rfl := t.injective ord q k
    exact r
  exact fun r => .inr ⟨_,q,r⟩

omit [Nonempty N] [Nonempty R] in
theorem graft_label (ord : IsOrd d) (pl : GraftData l₀ l₁ u g e l₂) (q : Offset g i j) :
    lookup l₁ i v ↔ lookup l₂ j v := by
  have t := offset_suffix s add₀
  rw [Exact.get pl]
  refine ⟨fun l => ⟨(t.into q).2,.inr ⟨_,q,l⟩⟩,?_⟩
  rintro ⟨_,⟨l,_⟩|⟨_,k,r⟩⟩
  · exact (t.lower q l).elim
  obtain rfl := t.injective ord q k
  exact r

omit add₀ in
theorem Install.detached (p : Install p₀ f l₀ u a y z) (frm : Frame d p₀ f l₀)
    (m : lookup f u h) (l : FormalPrefix h a) (v : Word (zero A) b h) (k : Le a b) :
    Detached p₀ f l₀ u z y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,q,t,n,rfl,c,g,w⟩ := p
  obtain rfl := frm.full.single n m
  have a₀ := scale_iff.mp t
  have r := offset_suffix s a₀
  refine ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,a₀,graft_preserved s a₀ c g w,c,g,?_⟩
  intro i j x a o x₀ y₀
  obtain ⟨_,_,p,u,b⟩ := ((Exact.get w).mp y₀).2.resolve_left (fun h => r.lower o h.1)
  obtain rfl := r.injective q.2.2.1.tree.ord o p
  obtain rfl := q.2.2.1.full.single x₀ u
  exact b.literal s l v k

#print axioms Install.detached

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
