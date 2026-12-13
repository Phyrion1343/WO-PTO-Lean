import OneYTruth.OmegaPTO.TableNative

/-! Physical result of one prepared MAX payment, including every
registered head needed to continue the native simulation. -/
namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr)
open scoped Classical
noncomputable section

variable {K r n i k x y c u : Nat} {M : Table K} {s H : Word K} {j l b : Fin K}
  {front : List Nat} {last : Nat} {A : Mountain} {v : Expr}
  {ha : build (front ++ [last]) = .ok A}
  {D : Ledger (Frame.ofMountain A) r n M}

theorem payment (pay : Payment r n M c u k H) (lastKey : b.val+1 = K)
    (step : RowStep v ha (D.beta k H c b) (D.C c) (D.C u))
    (d : D.Disciplined) (ready : D.Prepared k c u H) (f : D.FitsIn front.length)
    (ev : v.val = front ++ [last]) (dim : MountainKeyDimension A K) :
    ∃ E : Ledger (Frame.ofMountain step.B) r (n+(u-c)) (fire M c u k H),
      E.Disciplined ∧
      (∀ ⦃x⦄, x < u → (E.C x).val = (D.C x).val) ∧
      (∀ x, E.C (old c u x) = step.rightCol (D.C x)) ∧
      (∀ ⦃x a⦄, E.Uses x a →
        (x < u ∧ ∃ t, D.Uses x t ∧ t < D.C u ∧ a.val = t.val) ∨
        ∃ y t, x = old c u y ∧ D.Uses y t ∧ a = step.rightCol t) := by
  let p := PaymentStep.bridge pay lastKey step d ready f ev dim
  refine ⟨p.combine,p.combined,?_,PaymentStep.col_right pay step f,?_⟩
  · intro x xu
    change (PaymentStep.column step x).val = _
    rw [PaymentStep.col_left step xu]
    exact PaymentStep.place pay step f (D.pos xu pay.un)
  intro x a e
  rcases p.uses e with ⟨t,g,q,rfl⟩|⟨y,rfl,g⟩
  · have xu : x < u := by
      have lt := (d.lo g).trans_lt q
      rcases lt_trichotomy x u with l|rfl|l
      · exact l
      · exact (lt.ne rfl).elim
      · exact (lt.not_gt (D.pos l g.1)).elim
    exact .inl ⟨xu,t,g,q,p.place q⟩
  · obtain ⟨t,b,h⟩ := d.push_uses (step.readdress ev dim) f g
    exact .inr ⟨y,t,rfl,b,h⟩

end
end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.payment

