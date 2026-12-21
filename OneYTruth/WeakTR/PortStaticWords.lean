import OneYTruth.WeakTR.PortShadowIssue

/-! Visible ordinary children and their siblings can read only the old root. -/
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

def AllRoot (w : Obj A) := ∀ i x, AtPos w i x → x = Addr (zero A)

def Calm (f l : Obj A) := (¬Kind l (zero A) (normal A)) ∧
  ∀ i w, lookup f i w → i ≠ zero A → AllRoot w

def CalmState (x : Obj A) := ∃ d p f l, x = Diagram d p f l ∧ Calm f l

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CalmState.unpack : CalmState (Diagram d p₀ f l₀) ↔ Calm f l₀ := by
  constructor
  · rintro ⟨_,_,_,_,e,r⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj e
    exact r
  exact fun r => ⟨_,_,_,_,rfl,r⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllRoot.full (p : AllRoot w) (q : Word (zero A) b w) :
    ∀ i, InPort i b → Address w i (zero A) := by
  intro i l
  obtain ⟨_,t⟩ := q.find l
  unfold Address
  exact p _ _ t ▸ t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllRoot.only (p : AllRoot w) (q : Address w j x) : x = zero A :=
  (pair_split (p _ _ q)).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllRoot.no_tender (p : AllRoot w) (q : Tender J d w j m y) : False := by
  rcases q with ⟨_,⟨_,_,_,_,_,k,_⟩,_⟩|⟨_,(t|t),_⟩
  · exact private_ne _ _ _ (p _ _ ⟨_,_,k⟩)
  · exact Outside.ne (.inl rfl) _ (p _ _ t)
  exact Outside.ne (.inr (.inl rfl)) _ (p _ _ t)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllRoot.moves (p : AllRoot w)
    (h : Transport Eq D w y) (r : D (zero A) (zero A)) (u : Single D) : AllRoot y := by
  rintro j x ⟨_,_,v,t⟩
  obtain ⟨_,_,_,a,rfl,rfl,k⟩ := h.spec.mp v
  obtain rfl := p _ _ ⟨_,_,a,t⟩
  obtain ⟨_,l,rfl⟩ := k.real
  rw [u l r]

variable {arity : Obj A}
variable (pr : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Shadow.root (p : D i v) : i = zero A ↔ v = zero A := by
  constructor
  · intro h
    subst i
    rcases at_zero pr.raw.tree.ord with q|q
    · exact (SetTree.zero A _ (q.symm ▸ (pr.spine.ends p).2)).elim
    rcases pr.cover _ q with ⟨j,l⟩|⟨_,r⟩
    · rcases at_zero (member_ord pr.vis.tree.ord (pr.spine.ends l).1) with t|t
      · subst j
        exact pr.spine.single p l
      exact (SetTree.zero _ _ ((pr.spine.lt p l).mp t)).elim
    obtain ⟨_,t,_⟩ := r.1
    exact (SetTree.zero _ _ (r.after t)).elim
  rintro rfl
  rcases at_zero (member_ord pr.vis.tree.ord (pr.spine.ends p).1) with t|t
  · exact t.symm
  obtain ⟨_,l⟩ := pr.spine.all _ (pr.vis.tree.ord.1 _ (pr.spine.ends p).1 _ t)
  exact (SetTree.zero _ _ ((pr.spine.lt l p).mp t)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Shadow.root_at_zero (p : mem (zero A) e) : D (zero A) (zero A) := by
  rcases pr.cover _ p with ⟨_,l⟩|⟨_,r⟩
  · obtain rfl := (pr.root l).mpr rfl
    exact l
  obtain ⟨_,t,_⟩ := r.1
  exact (SetTree.zero _ _ (r.after t)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Shadow.root_solid (q : Calm f l₀) : ¬Kind l₁ (zero A) (normal A) := by
  rintro ⟨m,l⟩
  exact q.1 (pr.kind (pr.root_at_zero (pr.raw.data.domain l)) ⟨_,l⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Shadow.visible_word (q : Calm f l₀) (l : D i v)
    (k : lookup f' v y) (ne : v ≠ zero A) : AllRoot y := by
  obtain ⟨_,z⟩ := pr.vis.word (pr.spine.ends l).1
  have pos := (at_zero (member_ord pr.raw.tree.ord (pr.raw.full.domain k))).resolve_left
    (Ne.symm ne)
  exact (q.2 _ _ z (fun a => ne ((pr.root l).mp a))).moves (pr.word l z k)
    (pr.root_at_zero (pr.raw.tree.ord.1 _ (pr.raw.full.domain k) _ pos)) pr.spine.single

#print axioms Shadow.visible_word
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
