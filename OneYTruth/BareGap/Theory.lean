import OneYTruth.BareGap.History
import OneYTruth.Gap.Original

/-! # Bare finite blocks, section 1
Both endpoints use one and the same boundary. The external positive
integer is the actual number of blocks. No successor is taken on WO types.
For the local endpoint a single bound set is quantified outside all
blocks and all old ordinals. No family of local graphs is quantified. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Levels Check
variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {σ : ℕ → U} {ζ : ℕ → U → Prop} {p : Formula} {n : ℕ}

inductive Base : Formula → Prop
  | outerBase {p : Formula} : Boundary p → Base p
  | choice : Base (inside choiceAx)
  | hc : Base (inside hcAx)
  | vl : Base (inside (constructible Truth.checks))
  | noEnum : Base noEnumAx

structure Ground (V : ℕ → U → U → Prop) extends HeadData V where
  ac : Graph.Choice (part V)
  hc : Graph.HC (part V)
  vl : Constructible Truth.checks (part V)
  no : ¬∃ f, Graph.Surj V f omega height

theorem Base.first (h : Base p) : p.firstOrder := by
  cases h with
  | outerBase b => exact b.first
  | noEnum => exact noEnumAx_first
  | choice | hc | vl => exact inside_first _

theorem base_iff [Nonempty U] :
    (∀ p, Base p → Valid V (fun _ => True) p) ↔ Nonempty (Ground V) := by
  constructor
  · intro hyp
    obtain ⟨h⟩ := (boundary_iff (V := V)).mp (fun p b => hyp p (.outerBase b))
    have a := (inside_iff (constructible_first Truth.checks) h.inhabited).mp (hyp _ .vl)
    exact ⟨h,h.choice_iff.mp (hyp _ .choice),h.hc_iff.mp (hyp _ .hc),
      (constructible_real Truth.checks).mp (a (fun _ => ⟨h.omega,h.shared⟩)
        (fun _ _ => False) (fun _ => trivial)),h.noEnum_iff.mp (hyp _ .noEnum)⟩
  rintro ⟨M⟩ p hp
  cases hp with
  | outerBase h => exact M.boundary _ h
  | choice => exact M.choice_iff.mpr M.ac
  | hc => exact M.hc_iff.mpr M.hc
  | noEnum => exact M.noEnum_iff.mpr M.no
  | vl =>
    apply (inside_iff (constructible_first Truth.checks) M.inhabited).mpr
    exact fun _ _ _ => (constructible_real Truth.checks).mpr M.vl

/-- At one block the endpoint is the old head. For more blocks the
old head is checked by the certified row at a. -/
def Anchor (V : ℕ → U → U → Prop) (a A c g z : U) :=
  (c = a ∧ z = A) ∨ ∃ v t, Levels.Row V g a A v t

def Global (H : HeadData V) (n : ℕ) :=
  ∃ N c g z, NatAt V n N ∧ Index.Times V H.height N c ∧ Strict V c g z ∧
    Anchor V H.height H.carrier c g z

def anchor : Formula := alt (.and (.eq 0 17) (.eq 2 19)) (.ex 5 (.ex 6 (atRow 17 19 5 6)))
def plusAx (n : ℕ) : Formula :=
  .ex 17 (.ex 19 (.and (tag 5 17) (.and (tag 3 19)
    (.ex 18 (.ex 0 (.ex 1 (.ex 2 (.and (numeral n 18) (.and (Index.times 17 18 0)
      (.and strict anchor))))))))))

theorem plus_first (n : ℕ) : (plusAx n).firstOrder := by
  simp [plusAx,anchor,alt,firstOrder,tag,atRow_first,numeral_first,Index.times_first,strict_first]

theorem plus_real (n : ℕ) : (plusAx n).Real V D σ ζ ↔
    ∃ a A, V 5 a a ∧ V 3 A A ∧ ∃ N c g z, NatAt V n N ∧ Index.Times V a N c ∧
      Strict V c g z ∧ Anchor V a A c g z := by
  simp (disch := decide) only [plusAx,anchor,Anchor,real_alt,Real,tag,atRow_real,numeral_real,
    Index.times_real,strict_real,update_self,update_of_ne]

theorem plus_valid (H : HeadData V) (n : ℕ) :
    Valid V (fun _ => True) (plusAx n) ↔ Global H n := by
  constructor
  · intro h
    obtain ⟨a,A,e,f,m⟩ := (plus_real n).mp
      (h (fun _ => H.omega) (fun _ _ => False) (fun _ => trivial))
    rw [(H.nameHeight _).mp e,(H.nameA _).mp f] at m
    exact m
  exact fun h _ _ _ => (plus_real n).mpr
    ⟨_,_,(H.nameHeight _).mpr rfl,(H.nameA _).mpr rfl,h⟩

/-- Product addresses up to the cut (R,y), retaining the original
coordinates. In particular no recoding of outer pairs by replacement
is needed. -/
def Address (V : ℕ → U → U → Prop) (a R y i j : U) :=
  Mem V j a ∧ Index.Before V i j R y

def address (i j : ℕ) : Formula := .and (bel j 17) (Index.before i j 23 29)

def Prefix (V : ℕ → U → U → Prop) (a R y t : U) :=
  Head.Ord V t ∧ ∃ g,
    (∀ p, Mem V p g → ∃ i j r, Address V a R y i j ∧ Mem V r t ∧ Index.Triple V p i j r) ∧
    (∀ i j, Address V a R y i j → ∃ r, Index.Row V g i j r) ∧
    Index.Onto V t g ∧ Index.Compare V g

def initialChart : Formula :=
  .and (ordSet 0) (.ex 30
    (.and (.all 31 (.imp (bel 31 30) (.ex 32 (.ex 33 (.ex 34
      (.and (address 32 33) (.and (bel 34 0) (Index.triple 31 32 33 34))))))))
    (.and (.all 32 (.all 33 (.imp (address 32 33) (.ex 34 (Index.row 30 32 33 34)))))
      (.and (Index.onto 0 30) (Index.compare 30)))))

theorem chart_first : initialChart.firstOrder := by
  simp [initialChart,ordSet,transSet,address,Index.before,Index.onto,Index.compare,
    firstOrder,Formula.all,Formula.imp,bel,alt,iffF,Index.row_first,Index.triple_first]

theorem chart_real :
    initialChart.Real V D σ ζ ↔ Prefix V (σ 17) (σ 23) (σ 29) (σ 0) := by
  simp (disch := decide) only [initialChart,Prefix,Head.ord_real,address,Address,Index.before_real,
    Index.triple_real,Index.row_real,Index.onto_real,Index.compare_real,Real,real_all,real_imp,
    bel,Mem,update_self,update_of_ne]

/-- The last block has old length ω²·(q+1)+2. The prefix graph
collapses r full blocks and this part of the next block onto t. -/
def Clock (V : ℕ → U → U → Prop) (a w : U) (r : ℕ) (q t : U) :=
  ∃ R d u y s l, NatAt V r R ∧ Index.Times V w w d ∧ Succ V q u ∧ Index.Times V d u y ∧
    Succ V y s ∧ Succ V s l ∧ Mem V l a ∧ Prefix V a R l t

def clock (r : ℕ) : Formula :=
  .ex 23 (.ex 25 (.ex 26 (.ex 27 (.ex 28 (.ex 29
    (.and (numeral r 23) (.and (Index.times 20 20 25)
    (.and (succOf 21 26) (.and (Index.times 25 26 27) (.and (succOf 27 28)
    (.and (succOf 28 29) (.and (bel 29 17) initialChart))))))))))))

theorem clock_first (r : ℕ) : (clock r).firstOrder := by
  simp [clock,firstOrder,numeral_first,Index.times_first,succ_first,bel,chart_first]

theorem clock_real (r : ℕ) :
    (clock r).Real V D σ ζ ↔ Clock V (σ 17) (σ 20) r (σ 21) (σ 0) := by
  simp (disch := decide) only [clock,Clock,Real,numeral_real,Index.times_real,bel,Mem,
    succ_real,chart_real,update_self,update_of_ne]

def Piece (V : ℕ → U → U → Prop) (a A w z : U) (r : ℕ) :=
  ∀ q, Mem V q a → ∃ t g b, Clock V a w r q t ∧ History.Runs V t g b ∧
    (∃ v s, Levels.Row V g a A v s) ∧ ∀ x, Mem V x b → Mem V x z

def piece (r : ℕ) : Formula :=
  .all 21 (.imp (bel 21 17) (.ex 0 (.ex 1 (.ex 2
    (.and (clock r) (.and (history Truth.checks) (.and (.ex 5 (.ex 6 (atRow 17 19 5 6)))
      (.all 11 (.imp (bel 11 2) (bel 11 22))))))))))

theorem piece_first (r : ℕ) : (piece r).firstOrder := by
  simp [piece,Formula.all,Formula.imp,bel,firstOrder,clock_first,history_first,atRow_first]

theorem piece_real (r : ℕ) :
    (piece r).Real V D σ ζ ↔ Piece V (σ 17) (σ 19) (σ 20) (σ 22) r := by
  simp (disch := decide) only [piece,Piece,History.Runs,Real,real_all,real_imp,bel,Mem,
    clock_real,history_real (Truth.checked V),atRow_real,update_self,update_of_ne]

def blocks : ℕ → Formula
  | 0 => .eq 22 22
  | k+1 => .and (blocks k) (piece (k+1))

theorem blocks_first (k : ℕ) : (blocks k).firstOrder := by
  induction k <;> simp_all [blocks,firstOrder,piece_first]

theorem blocks_real (k : ℕ) : (blocks k).Real V D σ ζ ↔
    ∀ j < k, Piece V (σ 17) (σ 19) (σ 20) (σ 22) (j+1) := by
  induction k with
  | zero => simp [blocks,Real]
  | succ k h =>
    rw [blocks,Real,h,piece_real]
    exact (Nat.forall_lt_succ_right).symm

def minusAx (k : ℕ) : Formula :=
  .ex 17 (.ex 19 (.ex 20 (.and (tag 5 17) (.and (tag 3 19) (.and (tag 7 20)
    (.ex 22 (blocks k)))))))

def LocalSupply (H : HeadData V) (n : ℕ) :=
  ∃ z, ∀ j < n-1, Piece V H.height H.carrier H.omega z (j+1)

theorem minus_first (k : ℕ) : (minusAx k).firstOrder := by
  simp [minusAx,tag,firstOrder,blocks_first]

theorem minus_real (k : ℕ) : (minusAx k).Real V D σ ζ ↔
    ∃ a A w, V 5 a a ∧ V 3 A A ∧ V 7 w w ∧ ∃ z, ∀ j < k, Piece V a A w z (j+1) := by
  simp (disch := decide) only [minusAx,Real,tag,blocks_real,update_self,update_of_ne]

theorem minus_valid (H : HeadData V) (n : ℕ) :
    Valid V (fun _ => True) (minusAx (n-1)) ↔ LocalSupply H n := by
  constructor
  · intro h
    obtain ⟨a,A,w,e,f,p,m⟩ := (minus_real (n-1)).mp
      (h (fun _ => H.omega) (fun _ _ => False) (fun _ => trivial))
    rw [(H.nameHeight _).mp e,(H.nameA _).mp f,(H.nameOmega _).mp p] at m
    exact m
  exact fun h _ _ _ => (minus_real (n-1)).mpr
    ⟨_,_,_,(H.nameHeight _).mpr rfl,(H.nameA _).mpr rfl,(H.nameOmega _).mpr rfl,h⟩

def plus (n : ℕ) : Set Formula := {p | Base p ∨ p = plusAx n}
def minus (n : ℕ) : Set Formula := {p | Base p ∨ 1 < n ∧ p = minusAx (n-1)}

@[simp] theorem minus_one : minus 1 = {p | Base p} := by ext p; simp [minus]
theorem plus_pure (h : p ∈ plus n) : p.firstOrder := by
  rcases h with h|rfl
  · exact h.first
  exact plus_first n

theorem minus_pure (h : p ∈ minus n) : p.firstOrder := by
  rcases h with h|⟨_,rfl⟩
  · exact h.first
  exact minus_first _

theorem plus_models [Nonempty U] (n : ℕ) :
    (∀ p ∈ plus n, Valid V (fun _ => True) p) ↔ ∃ M : Ground V, Global M.toHeadData n := by
  constructor
  · intro h
    obtain ⟨M⟩ := base_iff.mp (fun p b => h p (.inl b))
    exact ⟨M,(plus_valid _ _).mp (h _ (.inr rfl))⟩
  rintro ⟨M,g⟩ p (b|rfl)
  · exact base_iff.mpr ⟨M⟩ _ b
  exact (plus_valid M.toHeadData _).mpr g

theorem minus_models [Nonempty U] (n : ℕ) :
    (∀ p ∈ minus n, Valid V (fun _ => True) p) ↔ ∃ M : Ground V, LocalSupply M.toHeadData n := by
  constructor
  · intro h
    obtain ⟨M⟩ := base_iff.mp (fun p b => h p (.inl b))
    refine ⟨M,?_⟩
    by_cases l : 1 < n
    · exact (minus_valid _ _).mp (h _ (.inr ⟨l,rfl⟩))
    exact ⟨M.omega,fun j m => by omega⟩
  rintro ⟨M,g⟩ p (b|⟨_,rfl⟩)
  · exact base_iff.mpr ⟨M⟩ _ b
  exact (minus_valid M.toHeadData _).mpr g

end OmegaY.PTO.Gap.Thin.Bare
