import OneYTruth.Gap.SetTreeLChoice

/-!
# Finiteness of ordinal labels with finite coordinates

This uses minimality inside the arithmetic model. Both the arguments
and their ordinal labels may be nonstandard integers.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

namespace Triangle
variable {x y : Obj A}

theorem number_prev (h : mem x (omega A)) :
    x = tag₀ A ∨ ∃ y, mem y (omega A) ∧ Adjoin y y x := by
  obtain ⟨i,rfl⟩ := (numbers A _).mp h
  rcases A.pred i with rfl|⟨j,rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,(numbers _ _).mpr ⟨_,rfl⟩,successor _ j⟩

theorem number_next (h : mem x (omega A)) (e : Adjoin x x y) : mem y (omega A) := by
  obtain ⟨i,rfl⟩ := (numbers A _).mp h
  exact (numbers A _).mpr ⟨A.raw.S i,ext fun z => (successor _ _ _).trans (e _).symm⟩

theorem prior (s : Cell x y) (p : mem x (omega A)) :
    (∀ i j, Cell i j → ¬Lt i j x y) ∨
      ∃ u v, Cell u v ∧ Lt u v x y ∧
        ∀ i j, Cell i j → Lt i j x y → Lt i j u v ∨ i = u ∧ j = v := by
  have y' := s.2.elim ((omega_ord A).1 _ p _) (fun e => e.symm ▸ p)
  rcases number_prev y' with rfl|⟨u,_,r⟩
  · rcases number_prev p with rfl|⟨u,_,r⟩
    · refine .inl ?_
      rintro i j _ (l|⟨_,l⟩) <;> exact zero _ _ l
    have h := (r _).mpr (.inr rfl)
    refine .inr ⟨u,u,⟨member_ord s.1 h,.inr rfl⟩,.inl h,?_⟩
    rintro i j w (l|⟨_,l⟩)
    · rcases (r _).mp l with m|rfl
      · exact .inl (.inl m)
      exact w.2.elim (fun t => .inl (.inr ⟨rfl,t⟩)) (fun t => .inr ⟨rfl,t⟩)
    exact (zero _ _ l).elim
  have h := (r _).mpr (.inr rfl)
  have e : mem u x := s.2.elim (fun t => s.1.1 _ t _ h) (fun t => t ▸ h)
  refine .inr ⟨x,u,⟨s.1,.inl e⟩,.inr ⟨rfl,h⟩,?_⟩
  rintro i j w (l|⟨rfl,l⟩)
  · exact .inl (.inl l)
  exact ((r _).mp l).elim (fun t => .inl (.inr ⟨rfl,t⟩)) (fun t => .inr ⟨rfl,t⟩)

theorem Rank.finite (h : Rank x y a) (p : mem x (omega A)) :
    mem a (omega A) := by
  let P (x y) := mem x (omega A) ∧ ∃ a, Rank x y a ∧ ¬mem a (omega A)
  have d : Relation P := by
    intro X Γ i j k l
    refine (k.mem (Expr.const _ _)).and (exObj ?_)
    intro Y Δ π m a u
    exact (rank_def (k.comp m) (l.comp m) u.expr).and (u.expr.mem (Expr.const _ _)).neg
  by_contra q
  obtain ⟨x,y,c,⟨p,a,w,n⟩,r⟩ := least_cell d ⟨_,_,h.1,p,_,h,q⟩
  apply n
  rcases prior c p with l|⟨u,v,t,k,e⟩
  · refine (numbers A _).mpr ⟨A.raw.zero,ext fun z =>
      iff_of_false (zero _ _) ?_⟩
    intro m
    obtain ⟨i,j,g,o⟩ := w.down m
    exact l _ _ g.1 o
  obtain ⟨b,g⟩ := rank t
  have j : mem u (omega A) := k.elim ((omega_ord A).1 _ p _) (fun e => e.1.symm ▸ p)
  have f : mem b (omega A) := Classical.byContradiction fun ne => r _ _ t k ⟨j,_,g,ne⟩
  refine number_next f ?_
  intro z
  constructor
  · intro m
    obtain ⟨i,j,q,o⟩ := w.down m
    rcases e _ _ q.1 o with l|⟨rfl,rfl⟩
    · exact .inl (q.strict g l)
    exact .inr (unique q g)
  rintro (l|rfl)
  · exact w.ord.1 _ (g.strict w k) _ l
  exact g.strict w k

theorem Bit.finite (h : Bit b x z) (p : mem x (omega A)) : mem z (omega A) := by
  obtain ⟨_,_,e,q⟩ := h
  exact q.finite (number_next p e)

theorem Join.finite (h : Join x y z) (p : mem x (omega A)) (q : mem y (omega A)) :
    mem z (omega A) := by
  rcases h with ⟨_,k,l⟩|⟨_,k,l⟩
  · exact l.finite (k.finite p)
  exact l.finite (k.finite q)

#print axioms Join.finite

end Triangle

end Build

end OmegaY.PTO.Gap.SetTree
