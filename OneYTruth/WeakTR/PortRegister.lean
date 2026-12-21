import OneYTruth.WeakTR.PortHistoryZero

/-! The history register of §2.3. One order for all good forests in the scene. A reset is allowed after advancing the actual history, while a split keeps that history. -/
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

namespace Register
variable {m h h' : Obj A} {α β γ : X → Obj A}

structure Ledger (J K : Class₂ A) (d b g t a e c : Obj A) : Prop where
  kb : Index J K d b g t
  scale : ProductScale t a e c

def Mark (g e a f j u : Obj A) :=
  mem j a ∧ ∃ i, lookup g f i ∧ lookup e (pair i j) u

theorem ledger (k : WRel J) (d : Obj A) (l : IsOrd a) :
    ∃ K b g t e c, Ledger J K d b g t a e c := by
  obtain ⟨K,b,g,t,p⟩ := index s k d
  obtain ⟨e,c,h⟩ := product_scale s (p.pos.ordinal p.ordered) l p.empty.2
  exact ⟨K,b,g,t,e,c,p,h⟩

theorem mark_def (g e a : Obj A) (k : Shown B Γ p) (l : Shown B Γ q) (t : Shown B Γ α) :
    Defined B Γ (fun z => Mark g e a (p z) (q z) (α z)) := by
  refine (Defined.arithmetic s (l.mem (.const _ a))).and (exObj s ?_)
  intro Y Δ π m i b
  let v := m.ground B
  exact Defined.arithmetic s (((Expr.const _ g).entry (k.comp v) b).and
    ((Expr.const _ e).entry (b.pair (l.comp v)) (t.comp v)))

namespace Ledger
variable (r : Ledger J K d b g t a e c)
include r
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem clear (v : mem j a) : Mark g e a (zero A) j j :=
  ⟨v,_,r.kb.empty.1,r.scale.initial _ v⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem exists_mark (l : Legal J d f) (v : mem j a) : ∃ u, Mark g e a f j u := by
  obtain ⟨i,x,k⟩ := r.kb.pos.at_point ((r.kb.valid _).mpr (.inr l))
  obtain ⟨u,h⟩ := r.scale.total _ _ k v
  exact ⟨u,v,_,x,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem bound (p : Mark g e a f j u) : mem u c := by
  obtain ⟨_,_,_,q⟩ := p
  exact r.scale.bound _ _ _ q

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem drop (p : Mark g e a f j u) (q : Mark g e a h k v)
    (w : PriorTo K h f ∨ (h = f ∧ mem k j)) : mem v u := by
  obtain ⟨_,_,y,z⟩ := p
  obtain ⟨_,_,y',z'⟩ := q
  apply (r.scale.less _ _ _ _ _ _ z' z).mpr
  rcases w with l|⟨rfl,l⟩
  · exact .inl ((r.kb.pos.lt r.kb.ordered y' y).mpr l)
  exact .inr ⟨r.kb.pos.domain.single y' y,l⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem advance (l : Legal J d f) (last : Final f i x)
    (p : Mark g e a f j u) (m : J x y) (w : mem y d) (v : mem k a) :
    ∃ h z v, Legal J d h ∧ Final h z y ∧ Later i z ∧ SetTree.Adjoin f (pair z y) h ∧
      Mark g e a h k v ∧ mem v u := by
  obtain ⟨h,z,o,t',q,n,b⟩ := push_history (K:=K) l last m w
  obtain ⟨v,r'⟩ := r.exists_mark o v
  exact ⟨h,z,v,o,t',q,n,r',r.drop p r' (.inl ⟨l.nonempty,.inr b⟩)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem exit (l : Legal J d f) (p : Mark g e a f j u) (v : mem k a) :
    Mark g e a (zero A) k k ∧ mem k u :=
  ⟨r.clear v,r.drop p (r.clear v) (.inl ⟨l.nonempty,.inl rfl⟩)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem split (l : Legal J d f) (p : Mark g e a f j u) (w : mem k j) (v : mem k a) :
    ∃ y, Mark g e a f k y ∧ mem y u := by
  obtain ⟨y,q⟩ := r.exists_mark l v
  exact ⟨y,q,r.drop p q (.inr ⟨rfl,w⟩)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem issue (x₀ : mem x d) (good : ¬Bad J x) (v : mem j a) :
    ∃ f u, Legal J d f ∧ Final f (zero A) x ∧ Mark g e a f j u ∧ mem u c := by
  obtain ⟨f,p,q⟩ := begin_history x₀ good
  obtain ⟨u,w⟩ := r.exists_mark p v
  exact ⟨f,u,p,q,w,r.bound w⟩
end Ledger

#print axioms ledger
#print axioms Ledger.advance
#print axioms Ledger.exit
#print axioms Ledger.split
end Register
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
