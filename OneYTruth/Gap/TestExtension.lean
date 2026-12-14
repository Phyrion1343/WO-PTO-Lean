import OneYTruth.Gap.Defined

/-!
# Conservativity of the program predicate definitions

The thin sentences use membership (symbol zero) and odd-indexed markers.
No positive even symbol is used, even in the history and clock formulas.
On the original carrier we interpret each such symbol by its pure test
in the original head and make it false outside the number sort.
-/
namespace OmegaY.PTO.Gap.Thin.TestExtension
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function OneY.PairPTO.Calibration

variable {U : Type} {V W : ℕ → U → U → Prop} {p : Formula}
    {exhaust : Bool} {i : ℕ}

def Original : Formula → Prop
  | .rel r _ _ => r = 0 ∨ r % 2 = 1
  | .neg p | .ex _ p | .exSet _ p => Original p
  | .and p q => Original p ∧ Original q
  | _ => True

def Agrees (V W : ℕ → U → U → Prop) := ∀ r, r = 0 ∨ r % 2 = 1 → V r = W r

theorem real (e : Agrees V W) (h : Original p)
    {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop} :
    p.Real V D σ ζ ↔ p.Real W D σ ζ := by
  induction p generalizing σ ζ with
  | rel r _ _ => simp only [Real,e r h]
  | eq | mem => exact Iff.rfl
  | neg _ ih => exact not_congr (ih h)
  | and _ _ ih jh => exact and_congr (ih h.1) (jh h.2)
  | ex _ _ ih => exact exists_congr fun _ => ih h
  | exSet _ _ ih => exact exists_congr fun _ => and_congr Iff.rfl (ih h)

theorem valid (e : Agrees V W) (h : Original p) {D : (U → Prop) → Prop} :
    Valid V D p ↔ Valid W D p :=
  ⟨fun d σ ζ hζ => (real e h).mp (d σ ζ hζ),fun d σ ζ hζ => (real e h).mpr (d σ ζ hζ)⟩

theorem matrix {small : Bool} (h : Matrix small p) : Original p := by
  induction h <;> simp_all [Original,bounded,bel]

theorem inside_original (h : Original p) : Original (inside p) := by
  have a (n) : Original (oldGuard n) := by
    induction n <;> simp_all [Original,oldGuard,tag]
  refine ⟨a _,?_⟩
  induction p <;> simp_all [Original,restrict,tag]

theorem basic {small : Bool} (h : Basic small p) : Original p := by
  cases h with
  | sep m _ => exact ⟨⟨.inl rfl,⟨.inl rfl,matrix m⟩⟩,⟨⟨.inl rfl,matrix m⟩,.inl rfl⟩⟩
  | _ => simp [extensional,pairAx,unionAx,emptyAx,infinityAx,regAx,inductiveSet,
      bounded,iffF,alt,bel,Original,Formula.all,Formula.imp]

theorem head (h : Head p) : Original p := by
  cases h with
  | basic b => exact basic b
  | replace m _ _ =>
    simp [replaceAx,Original,Formula.imp,Formula.all,iffF,bounded,bel,matrix m]

theorem boundary (h : Boundary p) : Original p := by
  cases h with
  | basic b => exact basic b
  | head a => exact inside_original (head a)
  | _ => simp [nameAx,oldAx,headTrans,omegaAx,numbers,sameOmega,heightAx,transSet,ordSet,
      inductiveSet,tag,number,bounded,iffF,alt,bel,Original,Formula.all,Formula.imp]

theorem pair (z x y : ℕ) : Original (Graph.pair z x y) := matrix (Pure.pair_matrix _ _ _)
theorem entry (f x y : ℕ) : Original (Graph.entry f x y) := matrix (Pure.entry_matrix _ _ _)
theorem onDomain (f x : ℕ) : Original (Graph.onDomain f x) := matrix (Pure.on_matrix _ _)
theorem graphSurj (f w a : ℕ) : Original (surj f w a) := by
  simp [surj,onDomain,Graph.onto,Graph.both,Original,Formula.all,Formula.imp,entry]

section Index
open Index

theorem ordinal (x : ℕ) : Original (Index.ordinal x) := by
  simp [Index.ordinal,transitive,Formula.all,Formula.imp,Original,bel]

theorem one (x : ℕ) : Original (Index.one x) := by
  simp [Index.one,zero,Formula.all,Original,bel,Graph.double,Graph.both,Graph.either,Formula.imp]

theorem point (mul : Bool) (x y i j : ℕ) : Original (Index.point mul x y i j) := by
  cases mul <;> simp [Index.point,alt,Original,bel,zero,Formula.all,one]

theorem iso (mul : Bool) (x y z : ℕ) : Original (Index.iso mul x y z) := by
  simp [Index.iso,clean,total,onto,Index.compare,Original,Formula.all,Formula.imp,iffF,before,
    bel,alt,row,triple,pair,point]

theorem op (mul : Bool) (x y z : ℕ) : Original (Index.op mul x y z) :=
  ⟨ordinal x,ordinal y,ordinal z,iso mul x y z⟩

theorem power (k x z : ℕ) : Original (Index.power k x z) := by
  induction k generalizing z with
  | zero => exact ⟨ordinal x,one z⟩
  | succ k ih => exact ⟨ih _,op true _ _ _⟩
end Index

section Layout
open Check

theorem numeral (n x : ℕ) : Original (Check.numeral n x) := by
  induction n generalizing x with
  | zero => exact .inl rfl
  | succ _ ih => exact ⟨ih _,matrix (Pure.succ_matrix _ _)⟩

theorem layout (k : ℕ) : Original (Check.layout k) := by
  have grid := matrix (GridFormula.grid_matrix k)
  have step (x y : ℕ) := matrix (Pure.succ_matrix x y)
  simp [Check.layout,grid,lengthAx,cutAx,clockAx,ticks,Original,step,
    power,Index.plus,Index.times,op,numeral,entry,onIndices,onDomain,Formula.imp,Formula.all,bel]
end Layout

section History
open Levels

theorem atRow (i a v t : ℕ) : Original (Levels.atRow i a v t) := by
  simp [Levels.atRow,bel,Original,triple,pair]

theorem history (C : Checks) : Original (Levels.history C) := by
  simp [Levels.history,ordSet,transSet,clean,total,rows,checkRow,Levels.single,limit,successor,
    definability,legal,defines,before,vacant,through,alt,bel,iffF,Formula.all,Formula.imp,
    Original,atRow,triple,pair,entry,matrix C.rowPure,matrix C.paramsPure,matrix C.changePure]

theorem packet (C : Checks) (k : ℕ) (cover : Bool) : Original (Thin.packet C k cover) := by
  cases cover <;> simp [Thin.packet,layout,top,history,atHeight,tag,atRow,Original,bel]

theorem sentences {C : Checks} {k : ℕ} (h : Sentences C k exhaust p) : Original p := by
  cases h with
  | outerBase b => exact boundary b
  | noEnum => simp [noEnumAx,Original,Formula.all,Formula.imp,graphSurj]
  | choice =>
    apply inside_original
    simp [choiceAx,Original,Formula.all,Formula.imp,onDomain,Graph.selects,entry]
  | hc =>
    apply inside_original
    simp [hcAx,Original,Formula.all,Formula.imp,graphSurj]
  | vl => exact inside_original ⟨history _,.inl rfl⟩
  | _ => simp [supplied,exhausted,Original,packet,Formula.all,Formula.imp,tag,number]
end History

theorem binary (p : BareRun.Binary) (e : V 0 = W 0) (w x y : U) :
    p.eval V w x y ↔ p.eval W w x y := by
  let σ := update (update (fun _ : ℕ => w) 0 x) 1 y
  have eq : (p.form 2 0 1).Real V (fun _ => True) σ (fun _ _ => False) ↔
      (p.form 2 0 1).Real W (fun _ => True) σ (fun _ _ => False) := by
    have tr (q : Formula) (m : Matrix false q) (τ : ℕ → U) :
        q.Real V (fun _ => True) τ (fun _ _ => False) ↔
          q.Real W (fun _ => True) τ (fun _ _ => False) := by
      induction m generalizing τ with
      | eq => exact Iff.rfl
      | mem => simp only [bel,Real,e]
      | neg _ ih => exact not_congr (ih τ)
      | both _ _ ih jh => exact and_congr (ih τ) (jh τ)
      | exists' _ _ _ ih => exact exists_congr fun u => ih _
      | bd _ _ _ _ ih =>
        simp only [bounded,Real,bel,e]
        exact exists_congr fun u => and_congr Iff.rfl (ih _)
    exact tr _ (p.small _ _ _) σ
  simpa (disch := decide) only [p.read,σ,update_self,update_of_ne] using eq

def values (H : HeadData V) (t : ℕ) (x y : U) : Prop :=
  ∃ hx : NatObj V x, ∃ hy : NatObj V y, (BareRun.formula t).eval (part V)
    (NatPlus.wObj H) (OldInduction.old H ⟨x,hx⟩) (OldInduction.old H ⟨y,hy⟩)

def extend (H : HeadData V) (r : ℕ) : U → U → Prop :=
  if r = 0 ∨ r % 2 = 1 then V r else values H ((r-2)/2)

theorem agrees (H : HeadData V) : Agrees V (extend H) := by
  intro r e
  simp only [extend,if_pos e]

theorem on_tests (H : HeadData V) (t : ℕ) : extend H (2*t+2) = values H t := by
  rw [extend,if_neg (by omega),show (2*t+2-2)/2 = t by omega]

theorem extension_named (H : HeadData V) (K : HeadData (extend H)) : BareRun.Named K := by
  have hw : K.omega = H.omega := (H.nameOmega _).mp ((K.nameOmega _).mpr rfl)
  have ew : NatPlus.wObj K = (show Old (extend H) from NatPlus.wObj (V := V) H) := Subtype.ext hw
  constructor
  · intro t x y d
    rw [on_tests] at d
    obtain ⟨hx,hy,_⟩ := d
    exact ⟨hx,hy⟩
  · intro t x y
    rw [ew,Tests,on_tests]
    have e := binary (V := part (extend H)) (W := part V) (BareRun.formula t) rfl
      (NatPlus.wObj (V := V) H) (OldInduction.old (V := V) H x) (OldInduction.old (V := V) H y)
    exact e.trans ⟨fun d => ⟨x.property,y.property,d⟩,fun ⟨_,_,d⟩ => d⟩

theorem preserved (M : Model exhaust i V) :
    ∀ q ∈ theory exhaust i, Valid (extend M.toHeadData) (fun _ => True) q := by
  letI : Nonempty U := ⟨M.omega⟩
  intro q h
  exact (valid (agrees M.toHeadData) (sentences h)).mp (model_iff.mpr ⟨M⟩ q h)

theorem expansion (M : Model exhaust i V) :
    ∃ W : ℕ → U → U → Prop, Agrees V W ∧
      (∀ q ∈ theory exhaust i, Valid W (fun _ => True) q) ∧
      ∀ t, Valid W (fun _ => True) (NamedTests.axiomFor t (BareRun.formula t)) := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨N⟩ := model_iff.mp (preserved M)
  exact ⟨extend M.toHeadData,agrees _,preserved M,
    fun t => (Defined.named_iff N.toHeadData).mpr (extension_named _ _) _ ⟨t,rfl⟩⟩

/-- The unrestricted two-sorted calculus with no fixed nonlogical
axioms proves the same original-language formulas after the expansion.
In particular this applies to all original first-order sentences. -/
theorem conservative (hp : Original p) :
    Derives (Readback.thin ∅) (Defined.axioms exhaust i) p ↔
      Derives (Readback.thin ∅) (theory exhaust i) p := by
  constructor
  · intro d
    apply complete
    intro X _ V D non _ hyp
    obtain ⟨M⟩ := (model_iff (exhaust := exhaust) (i := i) (V := V)).mp
      fun q h => (Defined.pure_valid non (Sentences.first h)).mp (hyp q h)
    obtain ⟨W,e,a,b⟩ := expansion M
    apply (valid e hp).mpr
    apply sound d (fun _ h => (Set.notMem_empty _ h).elim)
    intro q h
    apply (Defined.pure_valid non (Defined.first h)).mpr
    rcases h with h|⟨t,rfl⟩
    · exact a q h
    · exact b t
  · intro d
    apply complete
    intro X _ V D _ _ hyp
    exact sound d (fun _ h => (Set.notMem_empty _ h).elim) (fun q h => hyp q (.inl h))

end OmegaY.PTO.Gap.Thin.TestExtension
