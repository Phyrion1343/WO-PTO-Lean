import OneYTruth.BareGap.Realization

/-! Realization of the bare finite-block theory, including the interior anchor, no-enumeration and the placement of the original background. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Num V} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open NameEval NameEval.Schedule NameEval.Schedule.Blocks Envelope EarlyTable
open _root_.OmegaY.PTO.Gap.Thin.HeadClock.Segment.Words (slot slot_member slot_next)
namespace Assembly
variable {B : OldDef.Base} {n : ℕ}
    {S : Names.System (Index B.H 0) (Symbol B.H 0)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding B.H P}
    (vl : Constructible Truth.checks (part B.V)) (T : EarlyTable B.H 0 S)
    (M : Model B.H (stop B n) S P) (F : Copy C M.head)
    (e : ∀ x, (F.e x).val = view vl S x)
    (d : NameRead S C) (r : Rows S n) (h : Envelope.Induct C)
    {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

include T e d r in
theorem placed (ac : Graph.Choice (part B.V)) (hc : Graph.HC (part B.V))
    (no : ¬∃ f, Graph.Surj B.V f B.H.omega B.H.height) (L : RankTransfer.Placement B.H W D) :
    Bare.Placed (n+2) W D := by
  have a : Envelope.Induct C := fun {_} p => M.induction d T.stage p
  let G := M.head
  let i := Envelope.copy G C
  let m := Envelope.faithful G C
  let w := NatPlus.wObj G
  have v : (F.e (NatPlus.wObj B.H)).val = G.omega :=
    congrArg (fun x : Old P => x.val) F.omega
  have tag (x : Old P) (l : part (rel G C) 7 (i x) (i x)) : part P 7 x x := by
    apply (G.nameOmega _).mpr
    exact Sum.inl.inj l
  let A : Bare.Ground (rel G C) :=
    ⟨head G C a,iso_ac i m w (F.ac ac),iso_hc i m (F.hc hc v) tag,
      iso_vl i m w (F.vl vl),M.no_extension (d.query T.stage) F a no⟩
  exact ⟨_,_,A,global vl T M F e d r a,⟨Envelope.placed G C a (F.placed L)⟩⟩

theorem realize (p : Aux.Joint.Packed.Instance n W D) : Bare.Placed (n+2) W D := by
  obtain ⟨B,R,v,a,c,o,⟨L⟩,s⟩ := p
  obtain ⟨S,P,C,m,d,T,r,u⟩ := s.names v
  have y := local_rows (n:=n) v m d T r u
  obtain ⟨Q,b,M,F,e⟩ := Interior.new_model T v (interior B n) d.early y
  have dn : NameRead S (C.retag b) := d
  exact placed v T M F e dn r a c o L

#print axioms realize
end Assembly

end OmegaY.PTO.Gap.Thin.HeadClock.Segment
