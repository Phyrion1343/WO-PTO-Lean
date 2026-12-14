import OneYTruth.Gap.HistoryClass

/-!
# From generation of raw terms to both directions of set-level Def

The only decoding test is on names of the exact current stage.
The clause on earlier elements follows from the single membership
formula. The test for disagreement with the background is required
only for the concrete row constructed within the current budget.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Levels.History Certificates Truth Parse Function
attribute [local instance] indexOrder

variable {U W X F J Y N : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {a x d t : W} {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) X}
  {P : ℕ → S.Obj → S.Obj → Prop}

theorem old_definition (G : HeadData T) (tr : Head.Trans T a)
    (r : RowTest T a d t) (m : Mem T x a) :
    ∃ f p, Levels.Legal T (tests T) a d f p ∧ Levels.Defines T (tests T) a d t f p x := by
  obtain ⟨v,n,w,l,_⟩ := Truth.start r
  obtain ⟨v',n',w',_,l',h',s,e,_⟩ := r.1.push G w l m
  obtain ⟨k,c,hk⟩ := finite_succ G h'
  let σ := update (fun _ => n') 8 n
  obtain ⟨f,p,u⟩ := represented_mem G r 0 8 k hk σ (by
    intro j
    apply (c _).mpr
    by_cases h : j = 8
    · subst j; exact .inl ((s _).mpr (.inr rfl))
    exact .inr (update_of_ne h _ _))
  have fit (z : Inside T a) {y : W} (j : Val.Append T v' z.val y) :
      Match T a y σ (singletonEnv z ⟨x,m⟩) := by
    intro h
    apply (j.entry G l').mpr
    by_cases b : h = 8
    · subst h; exact .inl e
    simp [σ,singletonEnv,b]
  refine ⟨_,v',⟨w',n',k,l',c,p⟩,fun z => ?_⟩
  constructor
  · intro b
    have h := tr _ m _ b
    obtain ⟨y,g,r'⟩ := r.1.2.2 _ w' _ h
    exact ⟨h,y,g,r',(u _ g (push_length G r g l' c r') _ (fit ⟨z,h⟩ r')).mpr b⟩
  rintro ⟨h,y,g,r',b⟩
  exact (u _ g (push_length G r g l' c r') _ (fit ⟨z,h⟩ r')).mp b

namespace Model
variable (M : Model H k S P) {i : Index H k}

def Describes (S : Names.System (Index H k) X) (P : ℕ → S.Obj → S.Obj → Prop)
    (i : Index H k) (R : S.Obj → S.Obj → Prop) (f v : S.Obj) (x : X) :=
  ∀ y, S.child y x ↔ S.stage y < i ∧ Select P R f v (S.name y)

structure Generation (i : Index H k) (R : S.Obj → S.Obj → Prop) : Prop where
  correct : Correct P (M.level i) R
  decode : ∀ x, S.stage x = i → ∃ f v, Legal P (M.level i) f v ∧ Describes S P i R f v x
  build : ∀ f v, Legal P (M.level i) f v → ∃ x, S.stage x = i ∧ Describes S P i R f v x

def Tests (i : Index H k) (R : S.Obj → S.Obj → Prop) :=
  ∀ d t, Mem P d (M.level (table H i)) → Mem P t (M.level (finish H i)) →
    RowTest P (M.level i) d t → Differences P (M.level i) R (Graph.Entry P t)

variable {M} {R : S.Obj → S.Obj → Prop} {d t f v : S.Obj} {y : X}

theorem Generation.read (g : M.Generation i R) (r : RowTest P (M.level i) d t)
    (bad : Differences P (M.level i) R (Graph.Entry P t)) (l : Legal P (M.level i) f v)
    (e : Describes S P i R f v y) :
    Levels.Defines P (tests P) (M.level i) d t f v (S.name y) := by
  intro z
  rw [show Mem P z (S.name y) = S.mem z (S.name y) from
    congrFun (congrFun M.rows.member z) _, S.mem_iff]
  constructor
  · rintro ⟨x,m,rfl⟩
    obtain ⟨k,q⟩ := (e x).mp m
    have h := (M.level_show i _).mpr ⟨x,k,rfl⟩
    exact ⟨h,(select_iff M.head g.correct r bad l h).mp q⟩
  rintro ⟨m,q⟩
  obtain ⟨x,k,rfl⟩ := (M.level_show _ _).mp m
  exact ⟨x,(e x).mpr ⟨k,(select_iff M.head g.correct r bad l m).mpr q⟩,rfl⟩

theorem Generation.defn (g : M.Generation i R) (test : M.Tests i R)
    (r : RowTest P (M.level i) d t) :
    Levels.Def P (tests P) (M.level (advance H i)) (M.level i) d t := by
  obtain ⟨a,b,u,w,s⟩ := M.cover_row i
  obtain ⟨rfl,rfl⟩ := row_unique M.head s r
  have bad := test _ _ u w s
  constructor
  · intro x m
    obtain ⟨x,l,rfl⟩ := (M.level_show _ _).mp m
    rcases ((index_trichotomy H _ _).mp l).lt_or_eq with h|h
    · exact old_definition M.head (M.tower.step i).tr s ((M.level_show _ _).mpr ⟨x,h,rfl⟩)
    obtain ⟨f,v,q,e⟩ := g.decode x h
    exact ⟨_,_,(legal_iff s.1).mp q,g.read s bad q e⟩
  intro f v p
  have q := (legal_iff s.1).mpr p
  obtain ⟨x,l,e⟩ := g.build f v q
  exact ⟨S.name x,(M.level_show _ _).mpr ⟨x,l.trans_lt (advance_gt H _),rfl⟩,g.read s bad q e⟩

variable (M)

/-- The external Tarski relation is used only in this proof of the
successor clause. Neither it nor the whole indexed family needs a
graph in the target. -/
noncomputable def system
    (ok : ∀ i, ∃ R, M.Generation i R ∧ M.Tests i R) : System H M.head k where
  idx := M.idx
  level := M.level
  below := M.below
  omegaEq := M.omega
  tower := M.tower
  continuous := M.continuous
  ord_at := fun _ _ l => M.number_at l
  level_at := fun _ _ l => M.level_at l
  defn := fun i _ _ r => by
    obtain ⟨_,g,b⟩ := ok i
    exact g.defn b r

def Has (i : Index H k) :=
  ∃ g, S.mem g (M.level (finish H i)) ∧ Runs P (M.idx i) g (M.level i)

theorem has_iff (ok : ∀ i, ∃ R, M.Generation i R ∧ M.Tests i R) (i : Index H k) :
    M.Has i ↔ (M.system ok).Has i := by
  unfold Has System.Has
  simp only [system,M.rows.member]

theorem step (ok : ∀ i, ∃ R, M.Generation i R ∧ M.Tests i R)
    (i : Index H k) (earlier : ∀ j, j < i → M.Has j) : M.Has i :=
  (M.has_iff ok i).mpr ((M.system ok).step i
    fun j l => (M.has_iff ok _).mp (earlier j l))

#print axioms old_definition
#print axioms Generation.defn
#print axioms system
#print axioms step
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
