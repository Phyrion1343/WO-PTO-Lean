import OneYTruth.ACA.GeoPairPull
import OneYTruth.ACA.GeoPlanNat
import OneYTruth.ACA.GeoPlanTransfer

/-! Pull back induction from a coded reflection pair. All quantification
over labels, positions, and stage indices uses the same number domain. -/
namespace OneY.PairPTO.ACA.Transfer
open PairClause Second.PairSyntax

theorem pair_lower {N : Type} [Nonempty N] {W : Nat → N → N → Prop} {P : N → Prop}
    (h : Transfer standard W P) (ti : Induct (Definable W P) (W lessIndex))
    (n : Nat) {L E : N → Prop} (hl : Definable W P L) (he : Definable W P E)
    (valid : ∃ ρ, body.Real (language W (n+1) L E) (fun _ => False) ρ)
    (wo : Induct (Definable W P) (decode W L)) :
    Induct (Definable W P) (W (indexOf (Calibration.pair n).index)) := by
  obtain ⟨lo,z,less,⟨D⟩⟩ := h.arithmetic standard_less ti
  obtain ⟨G⟩ := h.pairing standard_left standard_right
  obtain ⟨u,get⟩ := h.function standard_fetch
  obtain ⟨A,eff,val⟩ := Geo.Plan.canonical (Nat.zero_lt_succ n)
  obtain ⟨B,internal,plan⟩ := h.plan D less G u get n A eff val
  exact h.pair_from_plan D less G u get (n+1) internal plan hl he valid wo

end OneY.PairPTO.ACA.Transfer

#print axioms OneY.PairPTO.ACA.Transfer.pair_lower
