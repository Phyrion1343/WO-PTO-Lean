import OneYTruth.OmegaPTO.RowOrdinary

/-! Combining private packages across a semantic payment. Compare
output heads using their actual provenance. Old frozen points may
be justified on either branch. -/
namespace OmegaY.PTO.Table.Ledger.Tracks
open Geometry Geometry.Frame Canonical Expansion
open Public

variable {K r n x i j k c u : Nat} {M : Table K} {front : List Nat} {last : Nat} {A : Mountain}
  {v : Dynamics.Expr} {ha : build (front ++ [last]) = .ok A}
  {β : Row} {t a b : Fin (Frame.ofMountain A).width}
  {D : Ledger (Frame.ofMountain A) r n M} {H : Word K}
  {s : Tracks D t x} {p : RowStep v ha β (D.C c) (D.C u)}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain p.B
local notation "R" => p.rightCol
local notation "L" => localCol p
local notation "h" => p.rightRow
local notation "N" => n+(u-c)
local notation "M₁" => fire M c u k H

structure Merged (s : Tracks D t x) (p : RowStep v ha β (D.C c) (D.C u))
    (E : Ledger (Frame.ofMountain p.B) r (n+(u-c)) (fire M c u k H)) : Prop where
  ok : Safe s p
  pay : Payment r n M c u k H
  band : InBand K k β
  disc : E.Disciplined
  left : ∀ ⦃i⦄, i < u → (E.C i).val = (D.C i).val
  right : ∀ i, E.C (old c u i) = p.rightCol (D.C i)
  roles : ∀ ⦃i a⦄, E.Uses i a →
    (i < u ∧ ∃ t, D.Uses i t ∧ t < D.C u ∧ a.val = t.val) ∨
    ∃ j b, i = old c u j ∧ D.Uses j b ∧ a = p.rightCol b

namespace Merged

variable {E : Ledger (Frame.ofMountain p.B) r (n+(u-c)) (fire M c u k H)} (g : Merged s p E) {y w : Fin (Frame.ofMountain p.B).width}

include g
theorem low_role (f : E.Uses i y) (lt : y.val < front.length) :
    i < u ∧ ∃ a, D.Uses i a ∧ a < D.C u ∧ y = L a := by
  rcases g.roles f with ⟨iu,a,q,l,e⟩|⟨j,b,rfl,q,rfl⟩
  · exact ⟨iu,a,q,l,g.ok.local_eq (s.head q) e⟩
  have bc : b < D.C c := lt_of_not_ge fun cb =>
    lt.not_ge (g.ok.late (s.head q) cb)
  have cu := D.pos g.pay.cu g.pay.un
  have jc : j < c := by
    have l := lt_of_le_of_lt (s.head_lower q) bc
    rcases lt_trichotomy c j with lt|rfl|gt
    · exact (l.not_gt (D.pos lt q.1)).elim
    · exact (lt_irrefl _ l).elim
    · exact gt
  rw [old_lt jc]
  exact ⟨jc.trans g.pay.cu,b,q,bc.trans cu,g.ok.right_eq (s.head q) bc⟩

theorem high_role (f : E.Uses i y) (lt : front.length ≤ y.val) :
    ∃ j b, i = old c u j ∧ D.Uses j b ∧ y = R b := by
  rcases g.roles f with ⟨_,a,q,_,e⟩|⟨j,b,rfl,q,rfl⟩
  · exact (lt.not_gt (e.trans_lt (g.ok.lim (s.head q)))).elim
  exact ⟨j,b,rfl,q,rfl⟩

theorem kept (f : E.Uses i y) : Kept s p y := by
  rcases g.roles f with ⟨_,a,q,l,e⟩|⟨_,b,_,q,rfl⟩
  · exact ⟨_,s.head q,.inr ⟨l,e⟩⟩
  · exact ⟨_,s.head q,.inl rfl⟩

noncomputable def price (s : Tracks D t x) (p : RowStep v ha β (D.C c) (D.C u)) (i : Nat) :=
  if i < u then s.gear i else p.rightRow (D.C (i-(u-c))) (s.gear (i-(u-c)))


theorem price_high (l : i < n) :
    price s p (old c u i) = h (D.C i) (s.gear i) := by
  have cu := g.pay.cu
  unfold price
  rcases lt_or_ge i c with lt|le
  · rw [old_lt lt,if_pos (lt.trans cu),p.fixed (D.pos lt (cu.trans g.pay.un))
      (s.technical l).last.occurs]
  · rw [old_ge le,if_neg (by omega),Nat.add_sub_cancel]

theorem packages (f : E.Uses i y) :
    ∃ f' X' Y', Bundle G (U K r) (Row.bump (price s p i) 0) y f' X' Y' ∧
      Kept s p f' ∧ Kept s p X' ∧ Kept s p Y' ∧ ∀ ⦃j b⦄, E.Uses j b → y < b → Y' < b := by
  rcases lt_or_ge y.val front.length with low|high
  · obtain ⟨iu,a,q,am,rfl⟩ := g.low_role f low
    rw [price,if_pos iu]
    obtain ⟨_,_,_,B,hf,hx,hy,before,l⟩ := g.ok.local_pack q
      (show D.Uses u (D.C u) from ⟨g.pay.un,.inl rfl⟩) am
    refine ⟨_,_,_,B,hf,hx,hy,?_⟩
    intro j b h' lt
    rcases lt_or_ge b.val front.length with bl|bl
    · obtain ⟨_,_,q',_,rfl⟩ := g.low_role h' bl
      exact before q' lt
    · exact Nat.lt_of_lt_of_le l bl
  · obtain ⟨j,a,rfl,q,rfl⟩ := g.high_role f high
    rw [g.price_high q.1]
    obtain ⟨_,_,_,B,hf,hx,hy,before,_⟩ := g.ok.right_pack q
    refine ⟨_,_,_,B,hf,hx,hy,?_⟩
    intro j b h' lt
    obtain ⟨_,_,_,q',rfl⟩ := g.high_role h' (Nat.le_trans high lt.le)
    exact before q' lt

end Merged
end OmegaY.PTO.Table.Ledger.Tracks
#print axioms OmegaY.PTO.Table.Ledger.Tracks.Merged.packages


