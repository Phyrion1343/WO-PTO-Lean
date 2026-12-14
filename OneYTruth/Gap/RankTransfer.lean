import OneYTruth.Gap.SetRank
import OneYTruth.Gap.Original

/-!
# Transferring ranks without assuming a collapse operator

The background used for the original arithmetic sets can be larger
than the interpreted universe. Only the head needs a transitive copy
in that background. We never require the source sets in the head.
-/
namespace OmegaY.PTO.Gap.Thin.RankTransfer
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Readback
open OldInduction (old)
open NatPlus (wObj)
variable {U N : Type} {V : ℕ → U → U → Prop} {W : ℕ → N → N → Prop}
  {D : (N → Prop) → Prop} {H : HeadData V} {i : ℕ}

def dom (d : Option ℕ) : BareRun.Binary :=
  match d with
  | none => {
    form := fun _ x _ => .eq x x
    eval := fun _ _ _ _ => True
    small := fun _ _ _ => .eq _ _
    slots := fun w x y j h => by simp [free] at h; omega
    read := fun _ _ _ => by simp [Real] }
  | some n => BareRun.formula n

def comparison (d : Option ℕ) (r : ℕ) : BareRun.Binary where
  form w x y :=
    alt (.and (.neg ((dom d).form w x x))
      (.and (.neg ((dom d).form w y y)) ((BareRun.formula lessIndex).form w x y)))
      (.and ((dom d).form w y y)
        (alt (.neg ((dom d).form w x x)) ((BareRun.formula r).form w x y)))
  eval V w x y :=
    (¬(dom d).eval V w x x ∧ ¬(dom d).eval V w y y ∧
      (BareRun.formula lessIndex).eval V w x y) ∨
    ((dom d).eval V w y y ∧
      (¬(dom d).eval V w x x ∨ (BareRun.formula r).eval V w x y))
  small w x y := Val.alt_matrix (.both (.neg ((dom d).small _ _ _))
    (.both (.neg ((dom d).small _ _ _)) ((BareRun.formula lessIndex).small _ _ _)))
    (.both ((dom d).small _ _ _)
      (Val.alt_matrix (.neg ((dom d).small _ _ _)) ((BareRun.formula r).small _ _ _)))
  slots w x y j h := by
    have := (dom d).slots w x x j
    have := (dom d).slots w y y j
    have := (BareRun.formula r).slots w x y j
    have := (BareRun.formula lessIndex).slots w x y j
    simp only [alt,free] at h
    grind only
  read w x y := by
    simp only [real_alt,Real,(dom d).read,(BareRun.formula r).read,(BareRun.formula lessIndex).read]

theorem reads (H : HeadData V) (d : Option ℕ) (r : ℕ) (x y : Num V) :
    (comparison d r).eval (part V) (wObj H) (OldInduction.old H x) (OldInduction.old H y) ↔
    Declared.padded (Eliminate.relation H) d r x y := by
  cases d <;> rfl

theorem rank (H : HeadData V) (p : BareRun.Binary) (L : Num V → Num V → Prop)
    (defn : ∀ x y, p.eval (part V) (wObj H) (OldInduction.old H x) (OldInduction.old H y) ↔ L x y)
    (h : Minima (Reals V) L) :
    ∃ f b : Old V, (∀ i : Num V, ∃ y, Mem (part V) y b ∧
      Graph.Entry (part V) f (OldInduction.old H i) y) ∧
      ∀ i y, Graph.Entry (part V) f (OldInduction.old H i) y → ∀ u, Mem (part V) u y ↔
        ∃ j, L j i ∧ Graph.Entry (part V) f (OldInduction.old H j) u := by
  obtain ⟨r,e⟩ := TestGraphs.relation H.model p (wObj H)
  have edge (i j : Num V) :
      Graph.Entry (part V) r (OldInduction.old H i) (OldInduction.old H j) ↔ L i j := by
    rw [e,and_iff_right (NatPlus.mem H i),and_iff_right (NatPlus.mem H j),defn]
  have m : SetRank.Min (part V) (wObj H) r := by
    rintro s sub ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := NatPlus.numbers H x (sub _ hx)
    have real : RealObj V s.val := by
      intro z hz
      exact (H.numbers _).mpr (sub ⟨z,H.closed s.property hz⟩ hz)
    obtain ⟨j,mj,b⟩ := h (Reduct.read V s.val) ⟨s.val,real,rfl⟩ ⟨i,hx⟩
    refine ⟨OldInduction.old H j,mj,?_⟩
    intro z hz l
    obtain ⟨k,rfl⟩ := NatPlus.numbers H z (sub _ hz)
    exact b k ((edge _ _).mp l) hz
  obtain ⟨f,b,t,u⟩ := SetRank.collapse H.model m
  refine ⟨f,b,fun i => t _ (NatPlus.mem H i),?_⟩
  intro i y hy z
  rw [u _ _ hy]
  simp only [BareRun.exists_num,edge]

structure Placement (H : HeadData V) (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop) where
  B : Background N
  e : N ≃ Num V
  agree : ∀ t x y, Eliminate.relation H t (e x) (e y) ↔ W t x y
  map : Old V → B.U
  mem : ∀ x y, B.mem (map x) (map y) ↔ Mem (part V) x y
  nums : ∀ n, map (OldInduction.old H (e n)) = B.num n
  pair : ∀ x y z, Graph.Pair (part V) z x y → map z = B.pair (map x) (map y)
  down : ∀ z y, B.mem z (map y) → ∃ x, map x = z
  source : ∀ p, D p → B.represents p

namespace Placement
variable (P : Placement H W D)

theorem row (f y : Old V) (n : N) :
    P.B.row (P.map f) n (P.map y) ↔ Graph.Entry (part V) f (OldInduction.old H (P.e n)) y := by
  obtain ⟨z,h⟩ := Image.pair H.model (OldInduction.old H (P.e n)) y
  rw [Background.row,← P.nums,← P.pair _ _ _ h,P.mem]
  constructor
  · exact fun m => ⟨z,m,h⟩
  · rintro ⟨w,m,q⟩
    exact Image.pair_unique H.model q h ▸ m

theorem agree_dom (d : Option ℕ) (x : N) :
    Descent.inside (Eliminate.relation H) d (P.e x) ↔ Descent.inside W d x := by
  cases d with
  | none => rfl
  | some n => exact P.agree _ _ _

theorem padded (d : Option ℕ) (r : ℕ) (x y : N) :
    Declared.padded (Eliminate.relation H) d r (P.e x) (P.e y) ↔ Declared.padded W d r x y := by
  simp only [Declared.padded,P.agree_dom,P.agree]

include P in
theorem lift (d : Option ℕ) (r : ℕ)
    (h : Minima (Reals V) (Declared.padded (Eliminate.relation H) d r)) :
    Induct D (Declared.padded W d r) := by
  obtain ⟨f,b,t,l⟩ := rank H _ _ (reads H d r) h
  intro Q hQ prog i
  by_contra fail
  obtain ⟨u,hu⟩ := P.source Q hQ
  obtain ⟨s,hs⟩ := P.B.separate (P.map b) (P.B.failure u (P.map f))
  have image (z : P.B.U) : P.B.mem z s ↔ ∃ a, P.map a = z ∧ Mem (part V) a b ∧
      ∃ x, ¬Q x ∧ Graph.Entry (part V) f (OldInduction.old H (P.e x)) a := by
    rw [hs]
    simp (disch := decide) only [Background.failure,Readback.Test.holds,Readback.Term.eval,
      update_self,update_of_ne]
    constructor
    · rintro ⟨m,v,ht,bad,pa⟩
      obtain ⟨a,rfl⟩ := P.down _ _ m
      obtain ⟨x,rfl⟩ := (P.B.numbers _).mp ht
      exact ⟨a,rfl,(P.mem _ _).mp m,x,mt (hu x).mpr bad,(P.row _ _ _).mp pa⟩
    · rintro ⟨a,rfl,m,x,bad,pa⟩
      exact ⟨(P.mem _ _).mpr m,_,(P.B.numbers _).mpr ⟨x,rfl⟩,mt (hu x).mp bad,
        (P.row _ _ _).mpr pa⟩
  obtain ⟨a,ha,ra⟩ := t (P.e i)
  obtain ⟨z,hz,minimal⟩ := P.B.regular s ⟨_,(image _).mpr ⟨a,rfl,ha,i,fail,ra⟩⟩
  obtain ⟨y,rfl,_,x,bad,rx⟩ := (image z).mp hz
  apply bad
  apply prog
  intro j lt
  by_contra no
  obtain ⟨c,hc,rc⟩ := t (P.e j)
  exact minimal _ ((P.mem _ _).mpr ((l _ _ rx _).mpr ⟨_,(P.padded d r _ _).mpr lt,rc⟩))
    ((image _).mpr ⟨c,rfl,hc,j,no,rc⟩)

end Placement

theorem back (M : Model true i V) (P : Placement M.toHeadData W D)
    (A : Declared.Order) (h : Valid V (fun _ => True) (Original.wo A)) :
    Induct D (Declared.padded W A.dom A.rel) := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨N,g⟩ := Eliminate.expanded M
  have m : ModelOf paBase (Eliminate.relation M.toHeadData) (Reals V) := by
    rw [← Eliminate.tests_eq]
    exact g.frame.aca
  letI : Nonempty (Num V) := g.frame.sorts.num
  exact P.lift _ _ (minima m (Declared.induction m ((Original.valid_wo M A).mp h).2))

#print axioms rank
#print axioms back

/-- Uniform over the internal inputs of the interpreted model.
No preassigned collapse, induction on the target, or tower of
arithmetic structures is required. -/
def Realize (i : ℕ) : Prop :=
  ∀ {N : Type} [Nonempty N] [Countable N] (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop),
    Countable {A // D A} → ModelOf paBase W D → (∀ p ∈ theoryAt (i+2), Valid W D p) →
    ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Model true i V),
      Nonempty (Placement M.toHeadData W D)

theorem transfer (hi : Realize i) {A : Declared.Order} (p : Original.proves i A) :
    Derives aca₀ (theoryAt (i+2)) (Descent.induction A.dom A.rel) := by
  apply countable_complete
  intro N _ _ W D count m base
  obtain ⟨U,V,M,⟨P⟩⟩ := hi W D count m base
  letI : Nonempty U := ⟨M.omega⟩
  have ok : Valid V (fun _ => True) (Original.wo A) :=
    sound p (fun _ h => False.elim h) (model_iff.mpr ⟨M⟩)
  intro ρ η _
  apply (Descent.induction_real _ _).mpr
  exact fun q h prog => back M P _ ok q h (fun a ih => prog a fun b l =>
    ih b ((Declared.within l.1 l.2.1).mpr l.2.2))

theorem strict (hi : Realize i) (A : Declared.Order)
    (pr : Original.proves i A) : A.otp < b (i+3) := by
  obtain ⟨t,fin,sub,d⟩ := Derives.support (transfer hi pr)
  obtain ⟨r,hr⟩ := find_bound (Fair.Code.presentation (i+2)) fin
    (show t ⊆ Set.range (Sentence.scheme (i+2)) from sub)
  have low : A.otp ≤ epsilonAbove (Fair.Code.presentation (i+2) r).otp := by
    apply Declared.obstruction (omega_otp _) A d
    intro M p hp
    obtain ⟨n,rfl,l⟩ := hr _ hp
    exact fair_sat _ M n l
  exact low.trans_lt ((fair_bound (i+1) r).trans_eq (Final.scale_eq seven _))

theorem bounds
    (low : ∀ i r, Thin.Defined.Tables true i (i+1) r)
    (high : ∀ i, Realize i) :
    (∀ i, b (i+2) ≤ Original.pto i ∧
      Original.pto i ≤ b (i+3) ∧
      Original.pto i < omegaType) ∧
    (⨆ i, Original.pto i) = omegaType := by
  have upper (i : ℕ) : b (i+3) ∈ upperBounds (Original.types i) := by
    rintro _ ⟨A,p,rfl⟩
    exact (strict (high i) A p).le
  have left (i : ℕ) : b (i+2) ≤ Original.pto i := by
    apply (fixed_fair_lub (i+1)).2
    rintro _ ⟨r,rfl⟩
    obtain ⟨P,h,l⟩ := Reduct.lower (Thin.Defined.lower (low i r))
    exact l.trans ((Declared.full_le P).trans (le_csSup ⟨_,upper i⟩ ⟨_,(Original.proves_iff _ _).mpr (Declared.accepts P h),rfl⟩))
  have right (i : ℕ) : Original.pto i ≤ b (i+3) :=
    csSup_le' (upper i)
  have lt (i : ℕ) := (right i).trans_lt (rho_lt (root _))
  refine ⟨fun i => ⟨left i,right i,lt i⟩,?_⟩
  have lub : IsLUB (Set.range fun i => Original.pto i) omegaType := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact (lt i).le
    · intro x hx
      apply (seeds_cofinal 2).2
      rintro _ ⟨i,rfl⟩
      exact (left i).trans (hx ⟨i,rfl⟩)
  exact lub.ciSup_eq


#print axioms strict
#print axioms bounds

end OmegaY.PTO.Gap.Thin.RankTransfer
