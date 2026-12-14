import OneYTruth.Gap.Layout
import OneYTruth.Gap.Levels
import OneYTruth.Gap.Readback
import OneYTruth.Gap.InternalHull

/-!
# The finite-dimensional thin sentences

The only syntactic parameter is the local check on formula codes,
valuations and Tarski clauses. The same language is used for V=L in
the head, the outer history and the exhaustion variant. The dimension
is fixed externally. Each supply axiom covers all internal numbers.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Levels Check

variable {U : Type} {V : ℕ → U → U → Prop} {σ : ℕ → U}
  {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}
  {C : Checks} {k : ℕ} {exhaust : Bool}

def constructible (C : Checks) : Formula :=
  .all 3 (.ex 0 (.ex 1 (.ex 2 (.and (history C) (bel 3 2)))))

def atHeight : Formula :=
  .ex 3 (.ex 4 (.ex 5 (.ex 6 (.and (tag 5 3) (.and (tag 3 4) (atRow 3 4 5 6))))))

def top (C : Checks) (cover : Bool) : Formula :=
  .ex 0 (.and (.eq 0 6) (.ex 1 (.ex 2
    (.and (history C) (.and atHeight (if cover then bel 11 2 else .eq 2 2))))))

def packet (C : Checks) (k : ℕ) (cover : Bool) : Formula :=
  .ex 2 (.ex 3 (.ex 5 (.ex 6 (.ex 7 (.ex 8 (.ex 9
    (.and (layout k) (top C cover))))))))

def supplied (C : Checks) (k : ℕ) : Formula :=
  .all 0 (.imp (number 0) (.all 1 (.imp (tag 5 1)
    (.all 4 (.imp (tag 7 4) (packet C k false))))))

def exhausted (C : Checks) (k : ℕ) : Formula :=
  .all 11 (.ex 0 (.and (number 0) (.ex 1 (.and (tag 5 1)
    (.ex 4 (.and (tag 7 4) (packet C k true)))))))

inductive Sentences (C : Checks) (k : ℕ) (exhaust : Bool) : Formula → Prop
  | outerBase {p : Formula} : Boundary p → Sentences C k exhaust p
  | choice : Sentences C k exhaust (inside choiceAx)
  | hc : Sentences C k exhaust (inside hcAx)
  | vl : Sentences C k exhaust (inside (constructible C))
  | noEnum : Sentences C k exhaust noEnumAx
  | supply : Sentences C k exhaust (supplied C k)
  | cover : exhaust = true → Sentences C k exhaust (exhausted C k)

theorem constructible_first (C : Checks) : (constructible C).firstOrder :=
  ⟨history_first C,trivial⟩

theorem packet_first (C : Checks) (k : ℕ) (cover : Bool) :
    (packet C k cover).firstOrder := by
  cases cover <;> simp [packet,layout_first,top,history_first,atHeight,tag,
    atRow_first,firstOrder,bel]

theorem Sentences.first {p : Formula} (h : Sentences C k exhaust p) : p.firstOrder := by
  cases h with
  | outerBase b => exact b.first
  | noEnum => exact noEnumAx_first
  | choice | hc | vl => exact inside_first _
  | _ => simp [supplied,exhausted,firstOrder,packet_first,Formula.all,Formula.imp,tag,number]

def Constructible (C : Checks) (V : ℕ → U → U → Prop) :=
  ∀ x, ∃ c H l, Levels.History V (localTests C V) c H l ∧ Mem V x l
def Top (C : Checks) (V : ℕ → U → U → Prop) (cover : Bool) (c x : U) :=
  ∃ H l, Levels.History V (localTests C V) c H l ∧
    (∃ a A v t, V 5 a a ∧ V 3 A A ∧ Levels.Row V H a A v t) ∧ (cover = true → Mem V x l)
def Packet (C : Checks) (V : ℕ → U → U → Prop) (k : ℕ) (cover : Bool) (n a w x : U) :=
  ∃ d f b c s u t, Layout V k n a d f w b c s u t ∧ Top C V cover c x

theorem constructible_real (C : Checks) :
    (constructible C).Real V D σ ζ ↔ Constructible C V := by
  simp (disch := decide) only [constructible,Constructible,real_all,Real,history_iff,
    bel,Mem,update_of_ne,update_self]

theorem atHeight_real :
    atHeight.Real V D σ ζ ↔ ∃ a A v t, V 5 a a ∧ V 3 A A ∧ Levels.Row V (σ 1) a A v t := by
  simp (disch := decide) only [atHeight,Real,tag,atRow_real,update_self,update_of_ne]

theorem top_real (C : Checks) (cover : Bool) :
    (top C cover).Real V D σ ζ ↔ Top C V cover (σ 6) (σ 11) := by
  cases cover <;> simp (disch := decide) [top,Top,Real,history_iff,atHeight_real,
    bel,Mem,update_self,update_of_ne]

theorem packet_real (C : Checks) (k : ℕ) (cover : Bool) :
    (packet C k cover).Real V D σ ζ ↔ Packet C V k cover (σ 0) (σ 1) (σ 4) (σ 11) := by
  simp (disch := decide) only [packet,Packet,Real,layout_real,top_real,update_self,update_of_ne]

theorem supplied_real (C : Checks) (k : ℕ) :
    (supplied C k).Real V D σ ζ ↔
      ∀ n, NatObj V n → ∀ a, V 5 a a → ∀ w, V 7 w w → Packet C V k false n a w (σ 11) := by
  simp (disch := decide) only [supplied,real_all,real_imp,Real,tag,number,NatObj,
    packet_real,update_self,update_of_ne]

theorem exhausted_real (C : Checks) (k : ℕ) :
    (exhausted C k).Real V D σ ζ ↔
      ∀ x, ∃ n, NatObj V n ∧ ∃ a, V 5 a a ∧ ∃ w, V 7 w w ∧ Packet C V k true n a w x := by
  simp (disch := decide) only [exhausted,real_all,Real,tag,number,NatObj,
    packet_real,update_self,update_of_ne]


structure Universe (C : Checks) (k : ℕ) (exhaust : Bool) (V : ℕ → U → U → Prop)
    extends HeadData V where
  ac : Graph.Choice (part V)
  hc : Graph.HC (part V)
  vl : Constructible C (part V)
  no : ¬∃ f, Graph.Surj V f omega height
  allN : ∀ n : Num V, Packet C V k false n.val height omega omega
  cover : exhaust = true → ∀ x, ∃ n : Num V, Packet C V k true n.val height omega x

theorem presentations [Nonempty U] :
    (∀ p, Sentences C k exhaust p → Valid V (fun _ => True) p) ↔
      Nonempty (Universe C k exhaust V) := by
  constructor
  · intro hyp
    obtain ⟨h⟩ := (boundary_iff (V := V)).mp (fun p b => hyp p (.outerBase b))
    have a := (inside_iff (constructible_first C) h.inhabited).mp (hyp _ .vl)
    have w := (h.nameOmega _).mpr rfl
    have l := (h.nameHeight _).mpr rfl
    refine ⟨h,(h.choice_iff.mp (hyp _ .choice)),h.hc_iff.mp (hyp _ .hc),
      (constructible_real C).mp (a (fun _ => ⟨h.omega,h.shared⟩) (fun _ _ => False)
        (fun _ => trivial)),h.noEnum_iff.mp (hyp _ .noEnum),?_,?_⟩
    · intro n
      exact (supplied_real C k).mp
        (hyp _ .supply (fun _ => h.omega) (fun _ _ => False) (fun _ => trivial))
          _ n.property _ l _ w
    · intro e x
      obtain ⟨n,b,a,ea,u,eu,p⟩ := (exhausted_real C k).mp
        (hyp _ (.cover e) (fun _ => x) (fun _ _ => False) (fun _ => trivial)) x
      rw [(h.nameHeight _).mp ea,(h.nameOmega _).mp eu] at p
      exact ⟨⟨n,b⟩,p⟩
  · rintro ⟨M⟩ p hp
    cases hp with
    | outerBase h => exact M.boundary _ h
    | choice => exact M.choice_iff.mpr M.ac
    | hc => exact M.hc_iff.mpr M.hc
    | noEnum => exact M.noEnum_iff.mpr M.no
    | vl =>
      apply (inside_iff (constructible_first C) M.inhabited).mpr
      exact fun _ _ _ => (constructible_real C).mpr M.vl
    | supply =>
      intro σ ζ _
      apply (supplied_real _ _).mpr
      intro n hn a ea w ew
      rw [(M.nameHeight _).mp ea,(M.nameOmega _).mp ew]
      obtain ⟨d,f,b,c,s,u,t,j,H,l,h,r,_⟩ := M.allN ⟨n,hn⟩
      exact ⟨d,f,b,c,s,u,t,j,H,l,h,r,by simp⟩
    | cover e =>
      intro σ ζ _
      apply (exhausted_real _ _).mpr
      intro x
      obtain ⟨n,p⟩ := M.cover e x
      exact ⟨n.val,n.property,_,(M.nameHeight _).mpr rfl,_,(M.nameOmega _).mpr rfl,p⟩

theorem Universe.read (M : Universe C k exhaust V) (n : Num V) :
    ∃ d f b c s u t H l, Layout V k n.val M.height d f M.omega b c s u t ∧
      Levels.History V (localTests C V) c H l ∧ ∃ v t, Levels.Row V H M.height M.carrier v t := by
  obtain ⟨d,f,b,c,s,u,t,p,H,l,h,⟨a,A,v,T,ha,hA,g⟩,_⟩ := M.allN n
  rw [(M.nameHeight _).mp ha,(M.nameA _).mp hA] at g
  exact ⟨d,f,b,c,s,u,t,H,l,p,h,v,T,g⟩

#print axioms Sentences.first
#print axioms presentations
#print axioms Universe.read

end OmegaY.PTO.Gap.Thin
