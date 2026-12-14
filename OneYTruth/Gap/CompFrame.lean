import OneYTruth.Gap.CompAlloc

/-! Atomic consistency at an endpoint with no winning challenge.
Opaque predicates are interpreted by the actual positive evidence
present there. A conflicting continuation would yield a win. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OneY.PairPTO.ACA
variable {K r m D n : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w : T.State} {d : Bool} {v : Store K r m X}

theorem startFinite (pay : T.data.pay 0 w) (n) : T.Pay w (T.numBudget n) :=
  Pay.lower pay (Prod.Lex.lt_iff.mpr (.inl (show r+3 < r+4 by omega))).le
    (fun _ a => T.fixed_fit _ _ a.high)

def frame (T : Setup K r m D X) (w : T.State) : Frame K r m ℕ (Real K r m X) X where
  eqN := Eq
  eqO := Eq
  lt := (· < ·)
  test := standard
  mem n y := T.Holds w true (.member n y)
  rel i t a := Monotone t ∧ T.Holds w true (.query i t a)

theorem compatible (e : T.data.pay 0 w) (h : ¬T.Win w) :
    ∃ B : Frame K r m ℕ (Real K r m X) X, B.eqN = Eq ∧ B.eqO = Eq ∧ B.lt = (· < ·) ∧
      B.test = standard ∧ ∀ d v a, T.data.ok w v → T.data.has w d v (.atom a) →
        Claim.Signed d (B.atom v a) := by
  refine ⟨T.frame w,rfl,rfl,rfl,rfl,?_⟩
  have bit (d) (b : Prop) (a : T.Holds w d (.bit b)) : Claim.Signed d b := by
    cases d with
    | false =>
      intro hb
      rw [Tag.bit_eq b hb] at a
      exact h (unit (startFinite e 1) a)
    | true =>
      apply Claim.pos.mpr
      by_contra hb
      rw [Tag.bit_ne b hb] at a
      exact h a.finish
  have legal (t) : (T.frame w).legal t ↔ Monotone t :=
    ⟨fun p i j l => le_of_lt_or_eq (p i j l),fun p _ _ l => (p l).lt_or_eq⟩
  intro d v a _ k
  change T.Holds w d (evalAtom .outer v a) at k
  cases a with
  | bot =>
    cases d with
    | true => exact False.elim (h (Holds.finish k))
    | false => exact id
  | numEq i j | test _ i j | same i j | below i j => exact bit _ _ k
  | legal t =>
    rw [Frame.atom,legal]
    exact bit _ _ k
  | past t u =>
    rw [Frame.atom,legal]
    exact bit _ _ k
  | mem i j =>
    cases d with
    | true => exact k
    | false => exact fun l => h (Holds.send k l (T.fixed_lt _ (show tick true < tick false by decide)))
  | call i t a =>
    rw [evalAtom] at k
    split at k
    next ok =>
      cases d with
      | true => exact ⟨ok.1,k⟩
      | false =>
        intro l
        have p : T.Holds w false (label .outer v (.atom (.call i t a))) := by
          rw [label,evalAtom,if_pos ok]
          exact k
        obtain ⟨_,_,phy,_⟩ := p
        have price := ordinary_lt phy
        rw [label,evalAtom,if_pos ok] at price
        exact h (k.send l.2 price)
    next bad =>
      cases d with
      | true => exact False.elim (h k.finish)
      | false => exact fun l => bad ⟨l.1,trivial⟩

end OmegaY.PTO.Gap.Comp.Setup
