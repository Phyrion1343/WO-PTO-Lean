import OneYTruth.OmegaPTO.RowBundle
import OneYTruth.OmegaPTO.TablePrepared
import OneYTruth.OmegaPTO.PublicLayout

/-! The physical part of a finite certificate. There may be unused
fields left after a payment. Each live head still owns one whole
package before the next live head. -/
namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame

variable {F : Frame} {K r n : Nat} {M : Table K}

structure Tracks (D : Ledger F r n M) (t : Fin F.width) (x : Nat) where
  positive : 0 < K
  disc : D.Disciplined
  mark : x < n
  field : Fin F.width → Prop
  gear : Nat → Row
  technical : ∀ ⦃i⦄, i < n → Technical F (D.C i) (gear i)
  short : ∀ ⦃a⦄, field a → Occurs F a Public.second
  pair : ∀ ⦃a b⦄, field a → field b → a < b → PTO.Path F Public.second a b
  full : ∀ ⦃i a⦄, i < n → field a → D.C i < a → PTO.Path F (Row.bump (gear i) 0) (D.C i) a
  sent : ∀ ⦃a⦄, field a → PTO.Path F Public.first a t
  marked : ∀ ⦃i⦄, i ≤ x → PTO.Path F Public.second (D.C i) t
  head : ∀ ⦃i a⦄, D.Uses i a → field a
  pack : ∀ ⦃i a⦄, D.Uses i a →
    ∃ f X Y, Bundle F (Public.U K r) (Row.bump (gear i) 0) a f X Y ∧
      field f ∧ field X ∧ field Y ∧ ∀ ⦃j b⦄, D.Uses j b → a < b → Y < b

namespace Tracks
variable {D : Ledger F r n M} {t : Fin F.width} {x i j : Nat} {a b : Fin F.width}
  (s : Tracks D t x)

theorem semantic (h : i < n) : s.field (D.C i) := s.head ⟨h,.inl rfl⟩

theorem before (nf : F.Normal) (h : s.field a) : a < t := (s.sent h).lt nf.toOrdered

theorem ground (nf : F.Normal) (f : s.field a) (g : s.field b) (l : a < b) :
    PTO.Path F Public.first a b := (s.pair f g l).at_bottom nf

theorem end_below (nf : F.Normal) {L : Nat} (l : t.val < L) (h : s.field a) : a.val < L :=
  lt_trans (s.before nf h) l

include s in
theorem bound (nf : F.Normal) {L : Nat} (l : t.val < L) : D.FitsIn L :=
  fun {_} h => s.end_below nf l (s.semantic h)

theorem price_high (nf : F.Normal) (h : i < n) : Public.second < Row.bump (s.gear i) 0 :=
  (s.technical h).large nf.toOrdered (s.short (s.semantic h))

include s in
theorem head_lower (h : D.Uses i a) : D.C i ≤ a := by
  rcases h with ⟨_,rfl|⟨_,_,_,_,ir,u,rfl,rfl⟩⟩
  · exact le_rfl
  · exact s.disc.lower ir u

theorem slack (nf : F.Normal) (h : i < n) :
    ∃ w j, s.field w ∧ s.field j ∧
      PTO.Path F Public.first (D.C i) w ∧ PTO.Path F Public.first w j := by
  obtain ⟨f,X,Y,p,_,hx,hy,_⟩ := s.pack (i:=i) (a:=D.C i) ⟨h,.inl rfl⟩
  exact ⟨X,Y,hx,hy,
    p.left.at_bottom nf,p.tag.at_bottom nf⟩

end Tracks
end OmegaY.PTO.Table.Ledger

