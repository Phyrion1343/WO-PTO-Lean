import OneYTruth.Gap.NameCopy

/-!
# Scanning internal collapse graphs

The scanned rows use the same predecessor equation as SetRank.
A candidate graph in a transitive search level satisfies that equation
internally iff it satisfies it in the whole name model.
-/
namespace OmegaY.PTO.Gap.Thin
open Reduct OneY.PairPTO.ACA.Second Formula Function Parse
open SetRank

namespace Parse.Passage
variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  (B : Passage V T)

theorem rank_eqn (w r f x y : U) : Eqn V w r f x y ↔
    Eqn T (B.e w) (B.e r) (B.e f) (B.e x) (B.e y) := by
  apply and_congr
  · apply B.forall_mem
    intro i
    apply imp_congr (B.entry _ _ _)
    constructor
    · rintro ⟨u,h⟩
      exact ⟨_,(B.entry _ _ _).mp h⟩
    rintro ⟨u,h⟩
    obtain ⟨u,rfl⟩ := (B.entry_coords h).2
    exact ⟨u,(B.entry _ _ _).mpr h⟩
  refine B.members_iff y (fun u => B.exists_mem w (fun i =>
    and_congr (B.entry _ _ _) (B.entry _ _ _))) ?_
  rintro u ⟨i,_,_,h⟩
  exact (B.entry_coords h).2

theorem rank_good (w r f : U) :
    SetRank.Good V w r f ↔ SetRank.Good T (B.e w) (B.e r) (B.e f) := by
  constructor
  · intro h x y t
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := B.entry_coords t
    exact ((and_congr (B.mem _ _) (B.rank_eqn _ _ _ _ _))).mp
      (h x y ((B.entry _ _ _).mpr t))
  exact fun h x y t => ((and_congr (B.mem _ _) (B.rank_eqn _ _ _ _ _))).mpr
    (h _ _ ((B.entry _ _ _).mp t))

end Parse.Passage

namespace HeadClock.Scan
variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {ζ : ℕ → U → Prop} {σ : ℕ → U}

def code : Formula :=
  .ex 1 (.ex 2 (.and (Graph.pair 0 1 2)
    (.ex 12 (.and (good 12) (Graph.entry 12 1 2)))))

theorem small : Matrix false code :=
  Val.ex_matrix _ (Val.ex_matrix _ (.both (Val.pair_matrix _ _ _)
    (Val.ex_matrix _ (.both (good_matrix _) (Val.entry_matrix _ _ _)))))

theorem real : code.Real V D σ ζ ↔ ∃ x y, Graph.Pair V (σ 0) x y ∧
    Value V (σ 6) (σ 7) x y := by
  simp (disch := decide) only [code,Real,Graph.pair_real,good_real,
    Graph.entry_real,Value,update_self,update_of_ne]

def Supported (V : ℕ → U → U → Prop) (p w r x y : U) :=
  ∃ f, Mem V f p ∧ SetRank.Good V w r f ∧ Graph.Entry V f x y

structure Read (V : ℕ → U → U → Prop) (p w r g : U) : Prop where
  clean : Graph.Clean V g w
  graph : ∀ x y, Graph.Entry V g x y ↔ Supported V p w r x y

theorem absolute {p : U} (H : HeadData V) (tr : Head.Trans V p) (u : Mem V H.omega p)
    (w r x y : Inside V p) :
    Value (inner V p) w r x y ↔ Supported V p w.val r.val x.val y.val := by
  let B := Inside.passage H tr u
  constructor
  · rintro ⟨f,q,t⟩
    exact ⟨_,f.property,(B.rank_good _ _ _).mp q,(B.entry _ _ _).mp t⟩
  rintro ⟨f,m,q,t⟩
  exact ⟨⟨f,m⟩,(B.rank_good _ _ _).mpr q,(B.entry _ _ _).mpr t⟩

theorem packs {p w r g : U} (H : HeadData V) (tr : Head.Trans V p) (u : Mem V H.omega p)
    (closed : Levels.History.Closed V p) (mw : Mem V w p) (mr : Mem V r p)
    (h : ∀ z, Mem V z g ↔ ∃ t : Inside V p, t.val = z ∧ ∃ x y,
      Graph.Pair (inner V p) t x y ∧ Value (inner V p) ⟨w,mw⟩ ⟨r,mr⟩ x y) :
    Read V p w r g := by
  let B := Inside.passage H tr u
  have actual (z : U) : Mem V z g ↔
      ∃ x y, Graph.Pair V z x y ∧ Supported V p w r x y := by
    rw [h]
    constructor
    · rintro ⟨t,rfl,x,y,l,q⟩
      exact ⟨_,_,(B.pair _ _ _).mp l,(absolute H tr u _ _ _ _).mp q⟩
    rintro ⟨x,y,l,f,m,t,e⟩
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := B.entry_coords (f := ⟨f,m⟩) e
    subst x y
    obtain ⟨z',a,b⟩ := closed.pair _ _ i.property j.property
    obtain rfl := Val.Bounded.pair_unique H l b
    exact ⟨⟨_,a⟩,rfl,i,j,(B.pair _ _ _).mpr b,
      (absolute H tr u _ _ _ _).mpr ⟨_,m,t,e⟩⟩
  constructor
  · intro z m
    obtain ⟨x,y,l,_,_,t,e⟩ := (actual _).mp m
    exact ⟨x,y,(t x y e).1,l⟩
  intro x y
  constructor
  · rintro ⟨z,m,b⟩
    obtain ⟨a,c,l,d⟩ := (actual _).mp m
    obtain ⟨rfl,rfl⟩ := b.injective l
    exact d
  intro s
  obtain ⟨z,t⟩ := Levels.History.pair_exists H x y
  exact ⟨_,(actual _).mpr ⟨_,_,t,s⟩,t⟩

end HeadClock.Scan
end OmegaY.PTO.Gap.Thin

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

open OneY.PairPTO.ACA.Second Formula Function Parse
theorem scan {i : Index H k} {w r : S.Obj} (u : Mem P M.head.omega (M.level i))
    (c : Closed P (M.level i)) (mw : Mem P w (M.level i)) (mr : Mem P r (M.level i)) :
    ∃ g, Mem P g (M.level (advance H i)) ∧ Scan.Read P (M.level i) w r g := by
  let p := M.level i
  let env := update (fun _ : ℕ => (⟨w,mw⟩ : Inside P p)) 7 ⟨r,mr⟩
  obtain ⟨g,t,h⟩ := Presented.restricted M.rows (advance_gt H i) {x | Mem P x p}
    (Set.ext (M.level_show i)) Scan.small env
  refine ⟨g,(M.level_show _ _).mpr t,
    Scan.packs M.head (M.tower.step _).tr u c mw mr ?_⟩
  intro z
  rw [h]
  exact exists_congr fun x => and_congr Iff.rfl Scan.real

#print axioms scan
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
