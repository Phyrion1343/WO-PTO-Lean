import OneYTruth.WeakTR.PortSingleFire

/-! A visible non-base tip is a carrier, a paying ordinary column, or a first-row reset. -/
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
def CutAtTip (M : ℕ) (ι : N) (D : Class₂ A) (d p f l u : Obj A) :=
  (∃ i y c, D i y ∧ Firing d p f l u i c ∧ Payment M ι (tag₁ A) (zero A) y) ∨
  (∃ i y a r, D i y ∧ Ordinary l u ∧ Boundary a r ∧ Link f r u i ∧
    ¬(i = zero A ∧ r = tag₁ A) ∧ Payment M ι (zero A) a y) ∨
  (Ordinary l u ∧ Link f (tag₁ A) u (zero A) ∧ Payment M ι (zero A) (tag₁ A) (slot A 3))

open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

omit s [Nonempty R] [Nonempty O] in
theorem Board.root (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
    (n : mem (slot A 3) (width ht₀ A M ι₀)) : D (zero A) (slot A 3) := by
  rcases bd.stock.cover (.inr rfl) n with ⟨_,v⟩|⟨_,_,_,p,l,_⟩
  · exact bd.mt.first v rfl ▸ v
  obtain ⟨_,_,t,_,q,_⟩ := bd.stock.ticket p
  exact (opposite (numeral_ord A (digit A 3)) l ((bd.mt.ends t).2.1.up q.begin_ord q.bounds.1)).elim

omit s [Nonempty R] [Nonempty O] in
theorem Matches.end_row (mt : Matches ht₀ M ι₀ D d p₀ f l₀)
    (q : D u x) (n : mem (slot A 3) x) :
    ∃ a h j y v, D j y ∧ Register.Later a h ∧ Stats ht₀ A M ι₀ x h v ∧ TopTag l₀ u v ∧
      Leg M ι₀ a x y ∧ mem (zero A) a ∧ Link f h u j := by
  obtain ⟨_,_,st,tall⟩ := mt.tall q n
  obtain ⟨_,_,_,p,w,s',tag,read⟩ := mt.rows q
  obtain ⟨rfl,rfl⟩ := st.unique ht₀ s'
  obtain ⟨_,l⟩ := w.find ⟨w.finish.1 _ tall _ (z_one A),.inr rfl⟩
  rcases read _ _ l with ⟨_,rfl,_⟩|⟨_,_,_,rfl,b,⟨pos,lev|⟨_,rfl⟩⟩,e⟩
  · exact (SetTree.irrefl _ tall).elim
  · exact ⟨_,_,_,_,_,b,lev,st,tag,e,pos,_,p,l⟩
  exact (SetTree.irrefl _ tall).elim

theorem Matches.cut (mt : Matches ht₀ M ι₀ D d p₀ f l₀) (q : D u x)
    (tip : Register.Later x (width ht₀ A M ι₀)) (bare : Bare d p₀ l₀ u)
    (root : D (zero A) (slot A 3)) (ne : u ≠ zero A) :
    CutAtTip M ι₀ D d p₀ f l₀ u := by
  have n := (mt.ends q).2.1.resolve_right (fun t => ne (mt.inj (t.symm ▸ q) root))
  obtain ⟨a,h,i,y,_,p,l,st,tag,e,pos,hit⟩ := mt.end_row q n
  rcases tag with ⟨k|k,rfl⟩|⟨k,rfl⟩
  · right
    have pay := ordinary_root ht₀ tip e l st
    rcases first_le (member_ord (omega_ord _) e.finite) pos with t|t
    · refine .inl ⟨_,_,_,_,p,.inl k,.inr ⟨t,l⟩,hit,?_,pay⟩
      rintro ⟨_,rfl⟩
      exact opposite (member_ord (numeral_ord _ _) l.1) (.inl t) l.1
    subst a
    have link := (mt.leg q p .one (numeral_ord _ _)).mp e
    by_cases z : i = zero A
    · subst i
      obtain rfl := mt.single p root
      exact .inr ⟨.inl k,link,pay⟩
    exact .inl ⟨_,_,_,_,p,.inl k,.inl ⟨rfl,rfl⟩,link,fun t => z t.1,pay⟩
  · rcases mt.frm.points _ bare.1.1 with ⟨b,_⟩|⟨b,_⟩|⟨_,_,v,_⟩|v
    · exact (Ordinary.off_exit mt.frm.data.single (.inl b) k rfl).elim
    · exact (Ordinary.off_exit mt.frm.data.single (.inr b) k rfl).elim
    · rcases v.chip with b|b <;> exact (tag₁₂ A (pair_split (b.unique mt.frm.data.single k)).1).elim
    exact (opposite (member_ord (numeral_ord _ _) (Le.down (HasPlace.link hit mt.frm.words v.2.2.2.1).2 (numeral_ord _ _) l.1))
      (first_le (member_ord (omega_ord _) e.finite) pos)
      (Le.down (HasPlace.link hit mt.frm.words v.2.2.2.1).2 (numeral_ord _ _) l.1)).elim
  obtain ⟨_,_,fire,sz,own⟩ := mt.carrier s bare k
  obtain ⟨_,_,_,q₀,w₀,s₀,_⟩ := mt.rows q
  obtain ⟨rfl,rfl⟩ := st.unique ht₀ s₀
  obtain rfl := sz.unique mt.frm.words ⟨_,q₀,w₀⟩
  obtain ⟨_,rfl⟩ := (own _ _).mp hit
  exact .inl ⟨_,_,_,p,fire,carrier_root ht₀ tip e l st⟩

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
