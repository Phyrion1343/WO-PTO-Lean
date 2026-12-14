import OneYTruth.Gap.NameMargin

/-! # A common address bound for the grid and its clocks -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {Γ : Set (X → U)} {H : HeadData V} {C : Coding H T} {k : ℕ}
  {a b c d e f g i j l o p r s t v w x y z : W} {mul : Bool}


theorem num_zero (H : HeadData V) (i : Num V) : cast H (zNum H) ≤ cast H i := by
  rw [cast_zNum]
  exact zero_le H _

theorem bump_le (H : HeadData V) {i j : Num V} (l : cast H i < cast H j) :
    cast H (bump H i) ≤ cast H j := by
  rw [bump_cast]
  exact next_le H l

theorem bump_lt (H : HeadData V) {i j : Num V} (l : cast H i < cast H j) :
    cast H (bump H i) < cast H (bump H j) :=
  (bump_le H l).trans_lt (show cast H j < cast H (bump H j) from bump_gt H j)

end OmegaY.PTO.Gap.Thin.HeadClock

namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)

variable {a b c d n : S.Obj}

theorem at_slots (q : Query S C) (B : Fold C (k+1) b)
    (p : Thin.Index.Times P b n d) {l : Num V} (L : Slots P n (M.nat l).val) :
    PacketTower.Below P d (M.idx (gate H k l)) := by
  let R := fun i j (u : Index H k) => ∃ e,
    L.tag i e (M.nat (ofLex u).1).val ∧ B.tag j e (ofLex (ofLex u).2)
  refine M.placed q ⟨R,l,?_,?_,?_⟩ p
  · intro i j w
    obtain ⟨e,u,z⟩ := B.total j w.2
    obtain ⟨v,m,r⟩ := L.total i w.1 e
    obtain ⟨h,rfl⟩ := M.numbers v ((omega_ord M.head).1 _
      ((M.head.numbers _).mp (M.nat l).property) _ m)
    exact ⟨toLex (h,toLex u),M.nat_strict.mp m,e,r,z⟩
  · letI := numOrder H
    rintro i j i' j' u v p t h ⟨e,g,r⟩ ⟨f,z,w⟩
    apply Prod.Lex.lt_iff.mpr
    rcases h with a|⟨rfl,a⟩
    · exact .inl (M.nat_strict.mp (L.strict p.1 t.1 (.inl a) g z))
    rcases B.strict p.2 t.2 a r w with ⟨rfl,rfl⟩|⟨rfl,a⟩
    · exact .inl (M.nat_strict.mp (L.strict p.1 t.1 (.inr ⟨rfl,rfl,rfl⟩) g z))
    exact .inr ⟨M.natural.mp (L.unique p.1 g z),a⟩
  intro Z Δ i j u h t v
  refine Def.any H.carrier ?_
  intro e
  exact (L.small C e h (M.nat_query q v.first)).and (B.read e _ t v.rest)

theorem margins (q : Query S C) (D : M.FullDigits) (N : Num P)
    (cut : Check.Cut P (k+1) N.val M.head.height a c) (r : Check.Succ P N.val n)
    (B : Fold C (k+1) b) (p : Thin.Index.Times P b n d) :
    ∃ l : Num V, PacketTower.Below P d (M.idx (gate H k l)) ∧
      Mem P (M.idx (gate H k (bump H (bump H l)))) c := by
  obtain ⟨pow,x,y,m,t,f,g,h,j,u⟩ := cut
  obtain ⟨z,v,w,hz,hv,hw,⟨e⟩⟩ := slot_exists M.head f g r h j
  have ow := omega_ord M.head
  have mt := PacketTower.finite_op M.head j
    (PacketTower.finite_op M.head h (PacketTower.numeral M.head f) ((M.head.numbers _).mp N.property))
    (PacketTower.numeral M.head g)
  have mw := ow.1 _ mt _ hw
  have mv := ow.1 _ mw _ hv
  obtain ⟨l,rfl⟩ := M.numbers z (ow.1 _ mv _ hz)
  obtain ⟨v,rfl⟩ := M.numbers v mv
  obtain ⟨w,rfl⟩ := M.numbers w mw
  obtain ⟨t,rfl⟩ := M.numbers t mt
  have le := bump_le H (M.nat_strict.mp hz)
  have lt := bump_lt H (le.trans_lt (M.nat_strict.mp hv))
  exact ⟨l,M.at_slots q B p e,M.gate_bound q D pow u
    (M.nat_strict.mpr (lt.trans_le (bump_le H (M.nat_strict.mp hw))))⟩

#print axioms margins
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
