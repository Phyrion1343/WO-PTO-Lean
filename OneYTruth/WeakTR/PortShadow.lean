import OneYTruth.WeakTR.PortHistoryUse

/-! Visible columns in the static argument. Each omitted forest is compared with its current one-port test. -/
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

variable {arity : Obj A}

def Hides (D : Class₂ A) (lib arity p i u e q w t y : Obj A) :=
  ∃ d r f l h, y = Diagram d r f l ∧ Frame d r f l ∧ mem (zero A) d ∧
    Mirrored (Image h (zero A)) lib arity u d r f l e q w t ∧
    ∀ v, (∃ j, Image h (zero A) j v) ↔ mem v e ∧ Hidden D p q i v

def Voucher (lib arity : Obj A) (J D : Class₂ A) (scene g h a p i u e q w t m n : Obj A) :=
  (m = n ∧ ∀ v, mem v e → ¬ Hidden D p q i v) ∨
    ∃ y, Hides D lib arity p i u e q w t y ∧ Bill J scene g h a y m n

structure Shadow (lib arity : Obj A) (J D : Class₂ A) (scene g h a d p f l e q w t : Obj A) : Prop where
  vis : Frame d p f l
  raw : Frame e q w t
  spine : Spine D d p e q
  cover : ∀ v, mem v e → (∃ i, D i v) ∨ ∃ i, Hidden D p q i v
  word : ∀ {i v x y}, D i v → lookup f i x → lookup w v y → Transport Eq D x y
  kind : ∀ {i v k}, D i v → Kind t v k → Kind l i k
  charge : ∀ {i v m n}, D i v → MarkAt t v m → MarkAt l i n →
    Voucher lib arity J D scene g h a p i v e q w t m n

def Shadowed (lib arity : Obj A) (J : Class₂ A) (scene g h a x y : Obj A) :=
  ∃ d p f l e q w t r, x = Diagram e q w t ∧ y = Diagram d p f l ∧
    Shadow lib arity J (Image r (zero A)) scene g h a d p f l e q w t

variable (pr : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Shadow.no_debt (t : D i v) (x : MarkAt l₁ v m)
    (y : ∀ z, mem z e → ¬ Hidden D p₀ p₁ i z) : MarkAt l₀ i m := by
  obtain ⟨n,k⟩ := pr.vis.mark (pr.spine.ends t).1
  rcases pr.charge t x k with ⟨rfl,_⟩|⟨_,⟨_,_,_,_,_,_,_,l,p,c⟩,_⟩
  · exact k
  obtain ⟨z,q⟩ := p.all _ l
  obtain ⟨r,s⟩ := (c z).mp ⟨_,q⟩
  exact (y _ r s).elim

theorem Shadow.bare (t : D i v) (m : Bare e p₁ l₁ v) : Bare d p₀ l₀ i := by
  refine ⟨pr.spine.last pr.vis.tree t m.1,?_⟩
  intro j r
  obtain ⟨w,b⟩ := pr.spine.all j (r.inside (pr.spine.ends t).1 pr.vis.tree.inside)
  exact pr.no_debt b (m.2 _ (pr.spine.up s pr.vis.tree pr.raw.tree t b r))
    (fun _ l k => Spine.clean pr.raw.tree t m.1 r l k)

omit pr

theorem Shadow.code (p : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁) :
    Shadowed lib arity J scene g h a (Diagram e p₁ f' l₁) (Diagram d p₀ f l₀) := by
  obtain ⟨r,rfl⟩ := code_row s p.spine.low p.spine.single p.vis.size
    (fun _ _ v => (p.spine.ends v).1)
  exact ⟨_,_,_,_,_,_,_,_,r,rfl,rfl,p⟩

theorem initial_shadow (frm : Frame d p₀ f l₀) :
    Shadow lib arity J (Stay d) scene g h a d p₀ f l₀ d p₀ f l₀ := by
  have sp : Spine (Stay d) d p₀ d p₀ := by
    refine ⟨stay_low s _,stay_single _,?_,fun i t => ⟨_,t,rfl⟩,?_,?_⟩
    · rintro _ _ ⟨q,rfl⟩
      exact ⟨q,q⟩
    · rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
      rfl
    rintro i _ _ ⟨m,rfl⟩
    exact ⟨fun p => ⟨_,p,frm.tree.inside _ _ m p,rfl⟩,by rintro ⟨_,p,_,rfl⟩; exact p⟩
  refine ⟨frm,frm,sp,fun i q => .inl ⟨_,q,rfl⟩,?_,?_,?_⟩
  · rintro i _ x y ⟨n,rfl⟩ p q
    obtain rfl := frm.full.single p q
    obtain ⟨_,_,v⟩ := frm.words.2 _ _ p
    refine unchanged_word v sp.single ?_
    intro a b k l
    have u : Link f b i k := ⟨_,p,_,_,l,(v.limits l).2.1,.inr rfl⟩
    exact ⟨frm.tree.ord.1 _ n _ (frm.prior _ _ _ u).2,rfl⟩
  · rintro _ _ _ ⟨_,rfl⟩ t
    exact t
  rintro _ _ _ _ ⟨_,rfl⟩ x y
  exact .inl ⟨x.unique frm.data.single y,
    fun v m t => t.not_visible s sp frm.tree frm.tree ⟨m,rfl⟩⟩

theorem shadow_start (frm : Framed x) : Shadowed lib arity J scene g h a x x := by
  obtain ⟨_,_,_,_,rfl,q⟩ := frm
  exact (initial_shadow s q).code s

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Shadow.columns (p : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁) :
    Columns D d f l₀ e f' l₁ :=
  ⟨p.spine.single,fun x => p.spine.ends x,p.spine.all,
    fun t x y => p.word t x y,fun t x => p.kind t x⟩

#print axioms shadow_start

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
