import OneYTruth.BareGap.LocalPlace

/-! Correctness of a graph built from shorter, checked prefixes. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {u v g : U} {s t : Addr H r}

def Has (d : ℕ) (A : Raw (Tests V)) (u : U) (s : Addr H r) :=
  ∃ g, Mem V g u ∧ Pass d A (fetch d A g) s

theorem Has.lift (p : Has d A u s) (sub : ∀ z, Mem V z u → Mem V z v) :
    Has d A v s := by
  obtain ⟨g,l,h⟩ := p
  exact ⟨g,sub _ l,h⟩

theorem Has.step (p : Has d A u s) (l : Live d s) (x : Axis H) :
    pool d A u s x ↔ clause A (maskRows d (pool d A u)) s x := by
  obtain ⟨g,m,q⟩ := p
  have e : Agree (maskRows d (pool d A u)) (maskRows d (fetch d A g)) s :=
    agree fun _ a b => pool_eq m (q.restrict b.le) a
  exact (pool_eq m q l x).trans ((q s l le_rfl x).trans e.equiv.symm)

theorem has_def (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    {u : X → U} {s : X → Addr H r} (d : ℕ) (l : Term Γ u) (q : Var H Γ s) :
    Def V Γ (fun x => Has d A (u x) (s x)) := by
  have a : Knows H (up Γ id) (fun w => fetch d A (r := r) w.2) :=
    fetch_small d A (Term.snd _ _)
  exact PacketTower.exists_mem l
    (pass_small P D d (w := fun w : X × U => fetch d A w.2) @a (q.comp (Map.fst Γ id)))

theorem finish (h : letI := numOrder H; KeyDecode.Numbers A)
    (past : ∀ t, Live d t → t < s → Has d A u t)
    (space : ∀ t, Live d t → t ≤ s → ∀ x, x < t.target → ∃ z, Mem V z v ∧ Record d A z t x)
    (write : ∀ z, Mem V z g ↔ Mem V z v ∧ Local.Write d A s u z) :
    Pass d A (fetch d A g) s := by
  apply validate (W := pool d A u)
  · intro t q l
    obtain ⟨b,m,p⟩ := past t q l
    exact ⟨_,readable_read d A b,p,pool_eq m p q⟩
  intro t q l x
  constructor
  · rintro ⟨z,m,c⟩
    obtain ⟨_,w,b,_,y,f,a⟩ := (write z).mp m
    obtain ⟨rfl,rfl⟩ := c.unique h q b f
    exact a
  intro e
  obtain ⟨z,m,c⟩ := space t q l x e.1
  exact ⟨z,(write _).mpr ⟨m,t,q,l,x,c,e⟩,c⟩

theorem target_mono (l : t ≤ s) : t.target ≤ s.target := by
  rcases l.eq_or_lt with rfl|h
  · exact le_rfl
  exact (earlier.mp h).elim LT.lt.le fun e => e.1.le

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
