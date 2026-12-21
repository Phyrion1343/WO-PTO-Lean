import OneYTruth.WeakTR.PortSingleJoint

/-! A visible proper descendant is taller than every gate at the beginning of a concealed tail. -/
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

open Spacing Prices
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
section
structure Stock (M : ℕ) (ι : N) (K D J : Class₂ A) (l u : Obj A) : Prop where
  single : Single J
  read : ∀ {x v}, J x v → ∃ a e i m, v = pair a e ∧ D i x ∧ MarkAt l i m ∧
    Receipt ht₀ M ι K x a e m ∧ Le e u
  charge : ∀ {i x m}, D i x → MarkAt l i m → m ≠ zero A → ∃ v, J x v
  cover : ∀ {y}, Le (slot A 3) y → mem y u → (∃ i, D i y) ∨ HiddenAt J y

variable {ht₀ : ModelOf numberTruth B.test B.sets}
section
omit s [Nonempty R] [Nonempty O]
variable (st₀ : Stock ht₀ M ι₀ K D J l₀ u)
include st₀

theorem Stock.ticket (p : Filed J x a e) :
    ∃ i m, D i x ∧ MarkAt l₀ i m ∧ Receipt ht₀ M ι₀ K x a e m ∧ Le e u := by
  obtain ⟨_,_,i,m,r,q,h,v,w⟩ := st₀.read p
  obtain ⟨rfl,rfl⟩ := pair_split r
  exact ⟨i,m,q,h,v,w⟩

theorem Stock.opened (v : D i x) (q : MarkAt l₀ i m) (p : m ≠ zero A) :
    ∃ a e, Filed J x a e := by
  obtain ⟨_,r⟩ := st₀.charge v q p
  obtain ⟨_,_,_,_,rfl,_⟩ := st₀.read r
  exact ⟨_,_,r⟩

theorem Stock.clear (v : D i x) (q : MarkAt l₀ i m)
    (p : ∀ a e, Filed J x a e → False) : MarkAt l₀ i (zero A) := by
  by_cases t : m = zero A
  · exact t ▸ q
  obtain ⟨_,_,b⟩ := st₀.opened v q t
  exact (p _ _ b).elim
end

structure Board (M : ℕ) (ι : N) (K D J : Class₂ A) (d p f l : Obj A) : Prop where
  mt : Matches ht₀ M ι D d p f l
  stock : Stock ht₀ M ι K D J l (width ht₀ A M ι)
end

section
open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

omit s [Nonempty R] [Nonempty O] in
theorem Matches.tall (q : D i y) (n : mem (slot A 3) y) :
    ∃ h v, Stats ht₀ A M ι₀ y h v ∧ mem (tag₁ A) h := by
  obtain ⟨_,a,_,p,t,st,_,rows⟩ := mt₀.rows q
  refine ⟨_,_,st,?_⟩
  obtain ⟨_,h,o⟩ := (mt₀.frm.points _ (mt₀.ends q).1).positive
  obtain rfl := SizeAt.unique mt₀.frm.words (show SizeAt f i a from ⟨_,p,t⟩) h
  rcases first_le t.finish o with l|l
  · exact l
  obtain ⟨_,m⟩ := t.find ⟨z_one _,.inr l⟩
  rcases rows _ _ m with ⟨_,_,_,eq⟩|⟨_,_,_,_,_,row,e⟩
  · exact (SetTree.irrefl _ (eq ▸ n)).elim
  have g := (e.bounds ht₀ (mt₀.ends q).2.2 st).2
  exact (opposite (member_ord t.finish g) (first_le (member_ord t.finish g)
    row.1) (l.symm ▸ g)).elim

omit s [Nonempty R] [Nonempty O] in
theorem Matches.next (q : D i y) (h : Receipt ht₀ M ι₀ K x a e m)
    (base : Le (slot A 3) x) (l : Leg M ι₀ (zero A) y x) : mem y a := by
  obtain ⟨_,_,v⟩ := mt₀.stats q
  obtain ⟨_,_,st,p⟩ := mt₀.tall q (base.up (mt₀.visible q) (l.bounds ht₀ (mt₀.ends q).2.2 v).1)
  rcases SetTree.Build.compare _ _ (mt₀.visible q) h.begin_ord with t|t|t
  · exact t
  · exact (SetTree.irrefl _ ((h.short (.inr t.symm) (mt₀.ends q).2.2 l st) ▸ p)).elim
  exact (SetTree.irrefl _ ((h.short (.inl t) (mt₀.ends q).2.2 l st) ▸ p)).elim
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.before (low : WRel D) (q : D i y) (h : Receipt ht₀ M ι₀ K x a e m)
    (base : Le (slot A 3) x) (onx : OnPath M ι₀ (zero A) x y) : mem y a := by
  let P (i : Obj A) := ∀ y, D i y → OnPath M ι₀ (zero A) x y → mem y a
  have pd : Wide P := by
    intro X Γ p i₀
    refine allObj s ?_
    intro Y Δ π c v t
    let k := i₀.comp (c.ground B)
    exact (low k t).imp ((path_low s M ι₀ (.const _ _) (.const _ _) t).imp
      (Defined.arithmetic s (t.mem (.const _ _))))
  refine Wide.induct s (P:=P) pd ?_ i y q onx
  intro j ih z b r
  have n := mt₀.ends b
  rcases r.down ht₀ n.2.2 with rfl|⟨w,t,p⟩
  · exact h.bounds.1
  obtain ⟨_,_,st⟩ := mt₀.stats b
  have wz := (t.bounds ht₀ n.2.2 st).1
  have wb := (numeral_ord _ _).1 _ n.2.2 _ wz
  rcases p.le ht₀ wb with l|l
  · rcases (mt₀.bottom b).mp t with ⟨_,rfl⟩|⟨i',r',g⟩
    · exact (SetTree.zero _ _ l).elim
    have h₀ : OnPath M ι₀ (zero A) w w := by
      obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord _).1 _ (full _ _) _ wb)
      exact ⟨_,_,_,rfl,rfl,rfl,.inl rfl⟩
    exact h.fence l (ih _ (mt₀.frm.tree.back n.1 r') _ g p) n.2.2 (h₀.up ht₀ t n.2.2)
  subst w
  exact mt₀.next b h base t

theorem Matches.avoids (low : WRel D) (q : D i y) (h : Receipt ht₀ M ι₀ K x a e m)
    (base : Le (slot A 3) x) (u : mem y e) : mem y a := by
  rcases SetTree.Build.compare _ _ (mt₀.visible q) (member_ord h.begin_ord h.bounds.1) with l|l|l
  · exact h.begin_ord.1 _ h.bounds.1 _ l
  · exact l.symm ▸ h.bounds.1
  exact mt₀.before s low q h base (h.span l u)

theorem Matches.less_end (low : WRel D) (q : D i y) (h : Receipt ht₀ M ι₀ K x a e m)
    (base : Le (slot A 3) x) (t : Le a y) : Le e y := by
  rcases SetTree.Build.compare _ _ h.limit (mt₀.visible q) with l|l|l
  · exact .inl l
  · exact .inr l
  exact (opposite (mt₀.visible q) t (mt₀.avoids s low q h base l)).elim
end


end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
