import OneYTruth.OmegaPTO.TableOutput

/-! Logical bookkeeping at the third technical cut. It emits one
foreign head at the previous root and no other additional real heads.
Every subsequent self-tail authorization uses only those heads. -/
namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr)
open scoped Classical
noncomputable section

variable {K r n k c u : Nat} {M : Table K} {H : Word K} {j : Fin K}
  {front : List Nat} {last : Nat} {A : Mountain} {v : Expr}
  {ha : build (front ++ [last]) = .ok A}
  {D : Ledger (Frame.ofMountain A) r n M}
  {U α : Row} {a X Y : Fin (Frame.ofMountain A).width}

theorem third (pay : Payment r n M c u k H) (q : D.Foreign k c H j)
    (step : RowStep v ha U (D.T k j (Word.head j H) c) X)
    (d : D.Disciplined) (f : D.FitsIn front.length)
    (ev : v.val = front ++ [last]) (dim : MountainKeyDimension A K)
    (p : Bundle (Frame.ofMountain A) U α (D.T k j (Word.head j H) c) a X Y)
    (high : InBand K r U) :
    ∃ E : Ledger (Frame.ofMountain step.B) r n M,
      E.Disciplined ∧ E.Prepared k c u H ∧
      (∀ x, E.C x = step.rightCol (D.C x)) ∧
      (∀ ⦃x b⦄, E.Uses x b →
        (x = H j-1 ∧ b.val = (D.T k j (Word.head j H) c).val) ∨
        ∃ t, D.Uses x t ∧ b = step.rightCol t) := by
  let w := step.readdress ev dim
  obtain ⟨rc,e,h⟩ := q.receipt pay d.toClean d.nest d.labels f step ev dim p high
  obtain ⟨E,g,s,b,v⟩ := rc.finish (d.push w f) h
  refine ⟨E,g,b,fun x => congrFun s.C x,?_⟩
  intro x z u
  rcases v u with a|⟨p,rfl⟩
  · exact .inr (d.push_uses w f a)
  · exact .inl ⟨p,e⟩

theorem relocate {T : Fin (Frame.ofMountain A).width}
    (step : RowStep v ha α T X)
    (d : D.Disciplined) (f : D.FitsIn front.length)
    (ev : v.val = front ++ [last]) (dim : MountainKeyDimension A K) :
    ∃ E : Ledger (Frame.ofMountain step.B) r n M,
      E.Disciplined ∧ (∀ x, E.C x = step.rightCol (D.C x)) ∧
      (∀ i j s x, E.T i j s x = step.rightCol (D.T i j s x)) ∧
      E.active = D.active ∧
      (∀ ⦃x b⦄, E.Uses x b → ∃ t, D.Uses x t ∧ b = step.rightCol t) := by
  let w := step.readdress ev dim
  exact ⟨_,d.push w f,fun _ => rfl,fun _ _ _ _ => rfl,rfl,
    fun {_ _} u => d.push_uses w f u⟩

end
end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.third
#print axioms OmegaY.PTO.Table.Ledger.relocate

