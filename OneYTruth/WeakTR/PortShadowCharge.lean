import OneYTruth.WeakTR.PortStaticMove

/-! Internal changes strictly decrease the combined mark by extending an actual history. -/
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

variable {arity hist : Obj A}
variable (pr : Shadow lib base (Test J (tag₁ A)) D hist g h top d p₀ f l₀ e p₁ f' l₁)
    (book : Register.Ledger (Test J (tag₁ A)) K hist b g t top h c)
    (hs : Histories J (Test J (tag₁ A)) lib base scene hist)
    (fr : Frozen (LockedPlay J base) J base scene top good key)
    (tgt : Framed y) (inside : mem y scene) (marks : Labelled y)
include pr book hs fr tgt inside marks

theorem Shadow.changed (host : D i v) (old : Tip D p₀ e p₁ i u)
    (ex : Exposed d p₀ l₀ i n₀) (rc : Bill (Test J (tag₁ A)) hist g h top x m n₀)
    (k : MirrorStep lib base (Test J (tag₁ A)) u v p₁ f' l₁ x y) :
    ∃ z, Shadowed lib base (Test J (tag₁ A)) hist g h top y z ∧
      StaticMove (Diagram d p₀ f l₀) z := by
  obtain ⟨_,_,_,_,_,rfl,l,rep,en,step⟩ := k
  have raw := Framed.unpack.mp tgt
  have k := scene_marked fr inside marks
  obtain ⟨_,entry,mv,en'⟩ := hs.more inside l (old.host host) rc.current_mem step en
  have new₀ := old.replace_mirror s pr.spine pr.vis.tree pr.raw.tree raw.tree host rep.parent l en'
  have w := l.down raw.tree.ord (old.host host)
  obtain ⟨_,m'⟩ := raw.mark w
  obtain ⟨_,c',v'⟩ := en'.charge s book new₀ (k.2.2 _ _ w m') rc mv entry
  obtain ⟨_,t,h₀,move⟩ := single_split s pr.vis ex v'
  exact ⟨_,(pr.replace s old host raw new₀ rep h₀ t m' c').code s,
    StaticMove.unpack.mpr ⟨Framed.unpack.mpr h₀,pr.vis,.inl ⟨_,_,_,fun _ => rfl,move⟩⟩⟩

theorem Shadow.hidden_split (ztop : mem (zero A) top) (k : Hidden D p₀ p₁ i z)
    (q : Divide e p₁ f' l₁ z m n₀ y) :
    ∃ z, Shadowed lib base (Test J (tag₁ A)) hist g h top y z ∧
      StaticMove (Diagram d p₀ f l₀) z := by
  obtain ⟨v,host,t⟩ := k.1
  obtain ⟨_,tip,l⟩ := q.1.1
  have last₀ := pr.descendant s k tip.1 l
  have n := l.inside tip.1 pr.raw.tree.inside
  have down : ∀ j, Trace (lookup p₁) v j → MarkAt l₁ j (zero A) := by
    intro j b
    refine q.1.2.2.2 _ (t.trans b) ?_
    rintro rfl
    have w := pr.raw.tree
    have p := b.le s w.inside (pr.spine.ends host).2
      (member_ord w.ord (pr.spine.ends host).2) (fun _ _ a b => w.back a b)
    exact SetTree.irrefl _ (p.down (member_ord w.ord (pr.spine.ends host).2) (k.after host))
  obtain ⟨_,_,_,ex,rc,old,_,_,_,_,_,rfl,src,pack,sf⟩ :=
    pr.active s book ztop host tip last₀ down
  obtain ⟨_,b⟩ := (sf.cover _ n).resolve_left ((old.range _ n).mp k)
  exact pr.changed s book hs fr tgt inside marks host old ex rc
    (pack.divide s sf src pr.raw old.limit (old.host host) (tag₀₁ A) fr.closed fr.numbers b q
      (prior J (tag₁ A)) (tag₁ A))

theorem Shadow.hidden_turn (ztop : mem (zero A) top) (o : IsOrd base)
    (tab : Archive base good key lib) (root : ¬Kind l₁ (zero A) (normal A))
    (k : Hidden D p₀ p₁ i z) (tip : Bare e p₁ l₁ z)
    (q : PaidTurn J base lib good scene e p₁ f' l₁ z y) :
    ∃ z, Shadowed lib base (Test J (tag₁ A)) hist g h top y z ∧
      StaticMove (Diagram d p₀ f l₀) z := by
  obtain ⟨_,host,t⟩ := k.1
  obtain ⟨_,_,_,ex,rc,old,_,_,_,_,_,rfl,src,pack,sf⟩ :=
    pr.active s book ztop host tip.1 k (fun _ l => tip.2 _ (t.trans l))
  obtain ⟨_,b⟩ := (sf.cover _ tip.1.1).resolve_left ((old.range _ tip.1.1).mp k)
  exact pr.changed s book hs fr tgt inside marks host old ex rc
    (pack.paid s src pr.raw sf b old.limit (old.host host) tip root fr tab o tgt q)

#print axioms Shadow.hidden_turn
#print axioms Shadow.hidden_split
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
