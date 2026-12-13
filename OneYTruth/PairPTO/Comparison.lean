import OneYTruth.PairPTO.ActualOrdinal
import OneY.PairPTO.Simulation

/-!
From rounds to the full source order. The initial target has one sentinel
and one additional column which pays for the final successor.
-/
namespace OneY.PairPTO
open OneY.Numeric

/-- A port must be chosen before the next round is known.
Only transitions to nonempty tables are needed in this comparison. -/
structure Ports (s n : Nat) where
  port : Nat → Scores → GeneratedExpr → Prop
  start : ∃ a, port n Scores.initial a ∧ rho a < seedRank (s+1)
  run : ∀ {m D a l E}, port m D a → Scores.Round s m D l E → 0 < l →
    ∃ b, port l E b ∧ StrictDescent b.val a.val

namespace Replay
open Source
variable {r s width : Nat} (P : Replay r s width) (B : Ports s (width+2))

def Represents (x : Point r) (a : GeneratedExpr) : Prop :=
  ∃ t z D, P.Mark x t z D ∧ B.port (z+1) D a

variable {x y : Point r} {a : GeneratedExpr}

theorem represents_top :
    ∃ b, P.Represents B (right r) b ∧ Order.succ (rho b) < seedRank (s+1) := by
  obtain ⟨a,ha,cap⟩ := B.start
  have step : Scores.Round s (width+2) Scores.initial (width+1) Scores.initial :=
    ⟨_,_,_,.refl,Nat.lt_succ_self _,rfl⟩
  obtain ⟨b,hb,lt⟩ := B.run ha step (Nat.zero_lt_succ _)
  exact ⟨b,⟨0,width,Scores.initial,P.initial,hb⟩,
    lt_of_le_of_lt (Order.succ_le_iff.mpr ((rho_lt_iff b a).mpr lt)) cap⟩

theorem step_down (hs : 0 < s) (ha : P.Represents B x a) (lt : Source.lt y x) :
    ∃ b, P.Represents B y b ∧ rho b < rho a := by
  obtain ⟨t,z,D,h,port⟩ := ha
  obtain ⟨u,w,E,step,nxt⟩ := P.descend hs h lt
  obtain ⟨b,hb,desc⟩ := B.run port step (Nat.zero_lt_succ _)
  exact ⟨b,⟨u,w,E,nxt,hb⟩,(rho_lt_iff b a).mpr desc⟩

theorem accessible (hs : 0 < s) (ha : P.Represents B x a) : Acc Source.lt x := by
  induction a using generatedOrder.wf.induction generalizing x with
  | h a ih =>
    apply Acc.intro
    intro y hy
    obtain ⟨b,hb,lt⟩ := P.step_down B hs ha hy
    exact ih b ((Ordinal.typein_lt_typein GeneratedLt).mp lt) hb

include P B in
theorem wellOrder (hs : 0 < s) : IsWellOrder (Point r) Source.lt where
  wf := by
    obtain ⟨b,hb,_⟩ := P.represents_top B
    have top := P.accessible B hs hb
    constructor
    intro x
    rcases right_top x with e | h
    · exact e.symm ▸ top
    · exact top.inv h
  trichotomous x y a b := by
    rcases lt_total x y with h | h | h
    · exact (a h).elim
    · exact h
    · exact (b h).elim

theorem below [IsWellOrder (Point r) Source.lt] (hs : 0 < s)
    (ha : P.Represents B x a) : Ordinal.typein Source.lt x ≤ rho a := by
  induction a using generatedOrder.wf.induction generalizing x with
  | h a ih =>
    apply le_of_forall_lt
    intro o ho
    obtain ⟨y,rfl⟩ := Ordinal.typein_surj Source.lt
      (ho.trans (Ordinal.typein_lt_type Source.lt x))
    obtain ⟨b,hb,lt⟩ := P.step_down B hs ha ((Ordinal.typein_lt_typein Source.lt).mp ho)
    exact lt_of_le_of_lt (ih b ((Ordinal.typein_lt_typein GeneratedLt).mp lt) hb) lt

include P B in
theorem strict_bound (hs : 0 < s) [IsWellOrder (Point r) Source.lt] :
    Ordinal.type (@Source.lt r) < seedRank (s+1) := by
  obtain ⟨b,hb,cap⟩ := P.represents_top B
  refine lt_of_le_of_lt (le_of_forall_lt ?_) cap
  intro o ho
  obtain ⟨y,rfl⟩ := Ordinal.typein_surj Source.lt ho
  rw [Order.lt_succ_iff]
  rcases right_top y with e | h
  · rw [e]
    exact P.below B hs hb
  · exact le_trans ((Ordinal.typein_lt_typein Source.lt).mpr h).le (P.below B hs hb)

end Replay

/-- A family of concrete witness orders. The indexing convention starts
at r=1. This is an external supremum, not a definition of WO-PTO. -/
theorem source_lub
    (P : ∀ n : Nat, Replay (n+1) (n+3) 6)
    (B : ∀ n : Nat, Ports (n+3) 8) :
    ∃ wo : ∀ n : Nat, IsWellOrder (Source.Point (n+1)) Source.lt,
      IsLUB (Set.range fun n => @Ordinal.type _ (@Source.lt (n+1)) (wo n)) alpha := by
  let wo := fun n => (P n).wellOrder (B n) (by omega)
  refine ⟨wo,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    letI := wo n
    exact ((P n).strict_bound (B n) (by omega)).le.trans (rho_lt_alpha (seedWord _)).le
  · intro o upper
    apply (alpha_lub 1).2
    rintro _ ⟨n,rfl⟩
    letI := wo n
    exact (Source.pair (n+1)).seedRank_le.trans (upper ⟨n,rfl⟩)

/-- Only the geometric port implementation remains as an input.
The source is the actual scheduled order, not an arbitrary family of orders. -/
theorem pair_order_bound {r : Nat} (B : Ports (r+2) 8) :
    ∃ wo : IsWellOrder (Source.Point r) Source.lt,
      let κ := @Ordinal.type _ (@Source.lt r) wo
      seedRank r ≤ κ ∧ κ < seedRank (r+3) := by
  let P := Layout.simulation r
  letI wo := P.wellOrder B (by omega)
  exact ⟨wo,(Source.pair r).seedRank_le,P.strict_bound B (by omega)⟩

theorem pair_order_lub (B : ∀ n : Nat, Ports (n+3) 8) :
    ∃ wo : ∀ n : Nat, IsWellOrder (Source.Point (n+1)) Source.lt,
      IsLUB (Set.range fun n => @Ordinal.type _ (@Source.lt (n+1)) (wo n)) alpha :=
  source_lub (fun n => Layout.simulation (n+1)) B

end OneY.PairPTO
#print axioms OneY.PairPTO.pair_order_bound
#print axioms OneY.PairPTO.pair_order_lub
#print axioms OneY.PairPTO.source_lub
