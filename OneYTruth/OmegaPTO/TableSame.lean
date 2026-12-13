import OneYTruth.OmegaPTO.RowFields

/-! Logical agreement of two track systems in a shared prefix. -/
namespace OmegaY.PTO.Table.Ledger.Tracks
open Geometry Geometry.Frame
variable {F G : Frame} {K r n x : Nat} {M : Table K} {D : Ledger F r n M} {E : Ledger G r n M}
  {t : Fin F.width} {t' : Fin G.width}

structure Same (s : Tracks D t x) (s' : Tracks E t' x) : Prop where
  active : E.active = D.active
  column : ∀ ⦃i⦄, i < n → (E.C i).val = (D.C i).val
  ticket : ∀ ⦃i j q y⦄, i < r → D.active i j q y → (E.T i j q y).val = (D.T i j q y).val
  gear : ∀ ⦃i⦄, i < n → s'.gear i = s.gear i
  field : ∀ ⦃a⦄, s.field a → ∃ b, s'.field b ∧ b.val = a.val

theorem Same.prepared {s : Tracks D t x} {s' : Tracks E t' x} (h : s.Same s')
    {k c u : Nat} {H : Word K} (v : D.Prepared k c u H) : E.Prepared k c u H := by
  intro i a b q ir ca au cb bn m j
  rw [h.active]
  exact v ir ca au cb bn m j

end OmegaY.PTO.Table.Ledger.Tracks

