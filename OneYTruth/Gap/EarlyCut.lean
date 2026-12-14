import OneYTruth.Gap.EarlyDefine
import OneYTruth.Gap.NameLayouts
import OneYTruth.Gap.NameIso

/-! The cut at the end of the first block exists as a genuine
address, including when the ordinal tuple has just one coordinate. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open HullTriangle
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {k : ℕ} {S : Names.System (Index H k) (Symbol H k)}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}

def Late (H : HeadData V) (i : Index H k) := ¬ ∃ j, i = baseDigit H k j

theorem late_read (H : HeadData V) (k : ℕ) : Readable H k (Late H) := by
  intro X Γ i l r
  have t : Input H Γ i := ⟨l,r⟩
  apply Def.neg
  refine exOrd ?_
  intro Y Δ π m j w
  apply index_eq (t.comp π (fun _ b => m.term (.inl b)))
  refine ⟨Term.const _,?_⟩
  intro u
  by_cases e : u = Fin.last k
  · simp only [baseDigit,setLast,ofLex_toLex,if_pos e]; exact w
  simp only [baseDigit,setLast,ofLex_toLex,if_neg e]
  exact Term.const _

theorem late_exists (H : HeadData V) (k : ℕ) : ∃ i : Index H k, Late H i := by
  refine ⟨gate H k (bump H (zNum H)),?_⟩
  rintro ⟨x,e⟩
  have t : baseDigit H k x < gate H k (bump H (zNum H)) :=
    (before_gate H).mpr (bump_gt H (zNum H))
  exact t.ne e.symm

theorem cut_exists (H : HeadData V) (k : ℕ) :
    ∃ a : Index H k, ∀ i, i < a ↔ ∃ j, i = baseDigit H k j := by
  obtain ⟨a,p,q⟩ := least_address (late_read H k) (late_exists H k)
  refine ⟨a,fun i => ⟨fun h => not_not.mp (q i h),?_⟩⟩
  rintro ⟨j,rfl⟩
  rcases lt_trichotomy (baseDigit H k j) a with l|l|l
  · exact l
  · exact (p ⟨j,l.symm⟩).elim
  obtain ⟨t,_,e⟩ := base_below H l
  exact (p ⟨t,e⟩).elim

noncomputable def blockEnd (H : HeadData V) (k : ℕ) := (cut_exists H k).choose

theorem before_end (H : HeadData V) (i : Index H k) :
    i < blockEnd H k ↔ ∃ j, i = baseDigit H k j := (cut_exists H k).choose_spec i

theorem early_lt (H : HeadData V) (k : ℕ) (i : O H) :
    baseDigit H k i < blockEnd H k := (before_end H _).mpr ⟨_,rfl⟩

def LateDef (S : Names.System (Index H k) (Symbol H k)) :=
  ∀ {i j : Index H k}, Late H i → i < j → ∀ {p : Formula}, Matrix false p → ∀ σ : ℕ → S.level i,
    ∃ y ∈ S.level j, ∀ x, S.mem x y ↔
      ∃ z : S.level i, z.val = x ∧ NotationAt.holds S i (update σ 0 z) p

namespace EarlyTable
variable (T : EarlyTable H k S) (vl : Constructible Truth.checks (part V))

include T vl in
theorem diagram (s : S.Minima) (late : LateDef S) (m : Mem P = S.mem) : Diagram S P := by
  refine ⟨m,fun _ => ⟨_,advance_gt H _⟩,?_,s⟩
  intro i j l p q σ
  by_cases b : Late H i
  · exact late b l q σ
  obtain ⟨t,rfl⟩ := not_not.mp b
  exact T.define vl l q σ

include T in
theorem cut_level (z : S.Obj) :
    z ∈ S.level (blockEnd H k) ↔ ∃ x, view vl S x = z := by
  rw [← T.union vl]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨i,e⟩ := (before_end H _).mp h
    exact ⟨next H i,x,e.trans_lt (base_lt H k (lt_next H i)),rfl⟩
  rintro ⟨i,m⟩
  exact S.nested (early_lt H k i).le m

include T in
theorem contains (x : Old V) : view vl S x ∈ S.level (blockEnd H k) :=
  (T.cut_level vl _).mpr ⟨x,rfl⟩

include T in
theorem early_down {z : S.Obj} {x : Old V} (m : S.mem z (view vl S x)) :
    ∃ y, view vl S y = z := by
  obtain ⟨y,_,e⟩ := (T.members vl _ _).mp m
  exact ⟨y,e⟩

theorem preimage (d : EarlyRead S C) (x : S.Obj) :
    Def V {fun i : Num V => i.val} (fun i =>
      ¬Mem P (view vl S (OldInduction.old H i)) x) :=
  ((read vl (Γ := {fun i : Num V => i.val}) d (OldInduction.old H) (.inl rfl)).mem (Coding.Computed.const C x)).neg

#print axioms cut_level
#print axioms diagram
include T in
theorem ord_iff (m : Mem P = S.mem) (x : Old V) :
    Head.Ord (part V) x ↔ Head.Ord P (view vl S x) := by
  have t (x : Old V) : Head.Trans (part V) x ↔ Head.Trans P (view vl S x) := by
    unfold Head.Trans
    rw [m]
    constructor
    · intro q y my z mz
      obtain ⟨a,rfl⟩ := T.early_down vl my
      obtain ⟨b,rfl⟩ := T.early_down vl mz
      exact (T.mem vl _ _).mp (q _ ((T.mem vl _ _).mpr my) _ ((T.mem vl _ _).mpr mz))
    exact fun q y my z mz => (T.mem vl _ _).mpr (q _ ((T.mem vl _ _).mp my) _
      ((T.mem vl _ _).mp mz))
  refine and_congr (t x) ?_
  constructor
  · intro h y hy
    rw [m] at hy
    obtain ⟨a,rfl⟩ := T.early_down vl hy
    exact (t _).mp (h _ ((T.mem vl _ _).mpr hy))
  intro h y hy
  apply (t _).mpr
  apply h
  rw [m]
  exact (T.mem vl _ _).mp hy

include T in
theorem inductive_omega (m : Mem P = S.mem) :
    Head.Inductive P (view vl S (NatPlus.wObj H)) := by
  have v := H.omega_head.1
  obtain ⟨a,h,e⟩ := v.1
  unfold Head.Inductive
  rw [m]
  refine ⟨⟨_,(T.mem vl _ _).mp h,fun z p => ?_⟩,?_⟩
  · obtain ⟨x,n,_⟩ := (T.members vl _ _).mp p
    exact e x n
  intro z l
  obtain ⟨x,n,rfl⟩ := (T.members vl _ _).mp l
  obtain ⟨y,t,s⟩ := v.2 _ n
  refine ⟨_,(T.mem vl _ _).mp t,fun u => ?_⟩
  rw [T.members vl,T.members vl]
  constructor
  · rintro ⟨j,g,rfl⟩
    rcases (s _).mp g with p|rfl
    · exact .inl ⟨_,p,rfl⟩
    exact .inr rfl
  rintro (⟨j,g,rfl⟩|rfl)
  · exact ⟨_,(s _).mpr (.inl g),rfl⟩
  exact ⟨_,(s _).mpr (.inr rfl),rfl⟩

include T in
theorem least_omega (d : EarlyRead S C) (m : Mem P = S.mem) :
    Head.Omega P (view vl S (NatPlus.wObj H)) := by
  refine ⟨T.inductive_omega vl m,?_⟩
  intro a r z p
  rw [m,T.members vl] at p
  obtain ⟨x,g,rfl⟩ := p
  obtain ⟨n,rfl⟩ := NatPlus.numbers H _ g
  by_contra h
  obtain ⟨i,b,min⟩ := choose_min H (BoundedDef.numbers H)
    (preimage vl d a) ⟨n,h⟩
  apply b
  have bound := (H.numbers _).mp i.property
  rcases Val.Bounded.decompose H bound with emp|⟨t,l,s⟩
  · obtain ⟨u,v,e⟩ := r.1
    have eq : view vl S (OldInduction.old H i) = u := by
      apply S.extensional
      intro y
      rw [T.members vl,← m]
      exact iff_of_false (fun ⟨w,p,_⟩ => emp w.val p) (e y)
    rwa [eq]
  let j : Num V := ⟨t,(H.numbers _).mpr (omega_sub H _ bound _ l)⟩
  obtain ⟨u,v,e⟩ := r.2 _ (not_not.mp (min j l))
  have eq : view vl S (OldInduction.old H i) = u := by
    apply S.extensional
    intro y
    rw [T.members vl,← m,e,m,T.members vl]
    constructor
    · rintro ⟨w,p,rfl⟩
      rcases (s w.val).mp p with l|q
      · exact .inl ⟨_,l,rfl⟩
      exact .inr (congrArg _ (Subtype.ext q))
    rintro (⟨w,p,rfl⟩|rfl)
    · exact ⟨w,(s w.val).mpr (.inl p),rfl⟩
    exact ⟨OldInduction.old H j,(s _).mpr (.inr rfl),rfl⟩
  rwa [eq]

#print axioms least_omega
end EarlyTable
end OmegaY.PTO.Gap.Thin.HeadClock
