import OneYTruth.Gap.NameOp

/-! # Short arithmetic with internal finite and head-sized operands -/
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

variable {a b c d : S.Obj} {mul : Bool}

def FullDigits := ∀ z, Mem P z M.head.height ↔ ∃ i, M.idx (baseDigit H k i) = z

theorem letter (q : Query S C) {i : Z → O H} (t : Term Δ (fun x => digit H (i x))) :
    C.Computed Δ (fun z => M.idx (baseDigit H k (i z))) := by
  apply M.ord_query q
  refine ⟨Term.const _,?_⟩
  intro j
  by_cases h : j = Fin.last k
  · simp only [baseDigit,setLast,ofLex_toLex,if_pos h]
    exact t
  simp only [baseDigit,setLast,ofLex_toLex,if_neg h]
  exact Term.const _

theorem short (q : Query S C) (D : M.FullDigits)
    (oa : Head.Ord P a) (ob : Head.Ord P b) (u : Mem P c M.head.omega)
    (bd : ∀ i j, Thin.Index.Point P mul a b i j → Mem P i c ∧ Mem P j M.head.height) :
    ∃ d, Thin.Index.Op P mul a b d := by
  obtain ⟨n,rfl⟩ := M.numbers _ u
  let R := fun i j (v : Index H k) => (M.nat (ofLex v).1).val = i ∧
    M.idx (baseDigit H k (ofLex (ofLex v).2 0)) = j
  refine M.operation q oa ob ⟨R,n,?_,?_,?_⟩
  · intro i j p
    obtain ⟨l,r⟩ := bd i j p
    obtain ⟨m,rfl⟩ := M.numbers _ ((omega_ord M.head).1 _ u _ l)
    obtain ⟨h,rfl⟩ := (D j).mp r
    exact ⟨toLex (m,toLex (fun _ => h)),M.nat_strict.mp l,rfl,rfl⟩
  · letI := numOrder H
    rintro i j t s z v _ _ h ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    apply Prod.Lex.lt_iff.mpr
    rcases h with l|⟨e,l⟩
    · exact .inl (M.nat_strict.mp l)
    exact .inr ⟨M.natural.mp e,0,fun _ d => (Fin.not_lt_zero _ d).elim,
      (base_lt H k).lt_iff_lt.mp ((M.idx_mem _ _).mp l)⟩
  · exact fun p r h => ((M.nat_query q h.first).eq p).and ((M.letter q (h.rest 0)).eq r)

theorem finite_op (q : Query S C) (D : M.FullDigits)
    (ma : Mem P a M.head.omega) (mb : Mem P b M.head.omega) (mul : Bool) :
    ∃ d, Thin.Index.Op P mul a b d ∧ Mem P d M.head.omega := by
  obtain ⟨c,f,n,h,t⟩ := PacketTower.finite_box M.head (mul := mul) ma mb
  have w := omega_ord M.head
  obtain ⟨d,s⟩ := M.short q D (mul := mul) (PairLex.member_ord w ma) (PairLex.member_ord w mb) n
    fun i j p => ⟨(t i j p).1,M.head.height_ord.1 _ (omega_below M.head) _
      (w.1 _ h _ (t i j p).2)⟩
  exact ⟨d,s,PacketTower.finite_op M.head s ma mb⟩

theorem delta (q : Query S C) (D : M.FullDigits) :
    ∃ s, Thin.Index.Plus P M.head.height M.head.omega s := by
  obtain ⟨x,m,mx⟩ := PacketTower.zero M.head
  obtain ⟨y,n,ny⟩ := M.head.least.1.2 _ m
  obtain ⟨z,h,zz⟩ := M.head.least.1.2 _ n
  have o : Thin.Index.One P y := ⟨x,mx,fun v => by rw [ny]; simp [mx v]⟩
  refine M.short q D M.head.height_ord (omega_ord M.head) h ?_
  rintro i j (⟨p,k⟩|⟨p,k⟩)
  · exact ⟨(zz i).mpr (.inl (PacketTower.zero_in_one M.head p o)),k⟩
  exact ⟨(zz i).mpr (.inr (PacketTower.one_eq M.head p o)),
    M.head.height_ord.1 _ (omega_below M.head) _ k⟩

#print axioms finite_op
#print axioms delta
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
