import OneYTruth.Gap.KeyDecode
import OneYTruth.Gap.NatPlus
import OneYTruth.Gap.PairGraph

/-!
# Numerical interface and bounded encoding of a table

A query is coded by ((j,q),(x,y)). All four arguments range over the
full internal number object. The outer set used as the edge real is
obtained by bounded separation. The query predicate must be supplied
in the pure bounded language. No truth requirement is placed on its
values at nonnumbers.
-/
namespace OmegaY.PTO.Gap.Thin.EdgeCode
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct Enumeration
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}

theorem projections (F : Frame V (fun _ => True)) (A : Raw (Tests V))
    (z : ∀ i, ¬Tests V lessIndex i A.zero)
    (s : ∀ i j, ¬Tests V lessIndex j (A.S i) ↔ Tests V lessIndex i j)
    (law : PA.PairLaw A (PA.numbers A)) (m : NatPlus.Mixed H A) :
    Nonempty (Projections V) := by
  apply PairGraph.projections H F A law
  · exact ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A z s m (σ := σ) w x y u⟩
  · exact ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A z s m (σ := σ) w x y u⟩

/-- Arguments occupy 10 through 13. The parameters of the query begin
at 16. Slots 14 and 15 hold the two projection graphs. -/
def query (p : Formula) :=
  bounded 8 1 (bounded 9 1 (bounded 10 1 (bounded 11 1 (bounded 12 1 (bounded 13 1
    (.and (Delta.entry 14 0 8) (.and (Delta.entry 15 0 9)
    (.and (Delta.entry 14 8 10) (.and (Delta.entry 15 8 11)
    (.and (Delta.entry 14 9 12) (.and (Delta.entry 15 9 13) p)))))))))))

theorem small {p : Formula} (a : Matrix true p) : Matrix true (query p) :=
  .bd _ _ (by decide) (.bd _ _ (by decide) (.bd _ _ (by decide)
  (.bd _ _ (by decide) (.bd _ _ (by decide) (.bd _ _ (by decide)
    (.both (Delta.entry_small (.inr (by decide))) (.both (Delta.entry_small (.inr (by decide)))
    (.both (Delta.entry_small (.inr (by decide))) (.both (Delta.entry_small (.inr (by decide)))
    (.both (Delta.entry_small (.inr (by decide))) (.both (Delta.entry_small (.inr (by decide))) a)))))))))))

theorem fresh {p : Formula} (a : ¬p.free false 2) : ¬(query p).free false 2 := by
  simp [query,bounded,bel,Delta.entry,Delta.dbl,alt,free,a]

def assign (σ : ℕ → U) (a b j q x y : U) :=
  update (update (update (update (update (update σ 8 a) 9 b) 10 j) 11 q) 12 x) 13 y

def env (H : HeadData V) (P : Projections V) (σ : ℕ → U) :=
  update (update (update σ 1 H.omega) 14 P.l) 15 P.r

def Sat (V : ℕ → U → U → Prop) (p : Formula) (σ : ℕ → U) :=
  p.Real V (fun _ => True) σ (fun _ _ => False)

theorem num_ex (H : HeadData V) (σ : ℕ → U) (h : σ 1 = H.omega)
    (i : ℕ) (ne : i ≠ 1) (p : Formula) :
    Sat V (bounded i 1 p) σ ↔ ∃ x : Num V, Sat V p (update σ i x.val) := by
  simp only [Sat,bounded,bel,Real,update_self,update_of_ne ne.symm,h]
  exact ⟨fun ⟨u,m,l⟩ => ⟨⟨u,(H.numbers _).mpr m⟩,l⟩,
    fun ⟨u,l⟩ => ⟨u.val,(H.numbers _).mp u.property,l⟩⟩

def pack (A : Raw (Tests V)) (j q x y : Num V) :=
  A.pair (A.pair j q) (A.pair x y)

theorem read_query (H : HeadData V) (A : Raw (Tests V)) (P : Projections V)
    (p : Formula) (σ : ℕ → U) (j q x y : Num V) :
    let z := pack A j q x y
    let s := update (env H P σ) 0 z.val
    Sat V (query p) s ↔
    Sat V p (assign s (A.pair j q).val (A.pair x y).val j.val q.val x.val y.val) := by
  intro z s
  have one : s 1 = H.omega := by simp [s,env]
  have l : s 14 = P.l := by simp [s,env]
  have r : s 15 = P.r := by simp [s,env]
  have t : s 0 = z.val := by simp [s]
  unfold query
  simp (disch := first | decide | simp [one]) only [num_ex H]
  simp (disch := first | decide | unfold Delta.Clean; omega) only
    [Sat,Real,Delta.entry_real,update_self,update_of_ne,l,r,t,P.left,P.right,A.fst_graph,
      A.snd_graph,z,pack,A.left_pair,A.right_pair,assign]
  constructor
  · rintro ⟨a,b,c,d,e,f,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
    simpa only [A.left_pair,A.right_pair] using h
  intro h
  refine ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  simpa only [A.left_pair,A.right_pair] using h

/-- A single bounded matrix can have arbitrary extra parameters.
The four slots need not be syntactically distinct inside the test. -/
def Bounded (H : HeadData V) (T : Num V → Num V → Num V → Num V → Prop) : Prop :=
  ∃ p : Formula, Matrix true p ∧ ¬p.free false 2 ∧ ∃ σ : ℕ → U,
    ∀ τ : ℕ → U, (∀ i, 16 ≤ i → τ i = σ i) → τ 1 = H.omega →
      ∀ j q x y : Num V, τ 10 = j.val → τ 11 = q.val → τ 12 = x.val → τ 13 = y.val →
        (Sat V p τ ↔ T j q x y)

theorem encode (A : Raw (Tests V)) (P : Projections V)
    {T : Num V → Num V → Num V → Num V → Prop} (b : Bounded H T) :
    ∃ e, RealObj V e ∧ ∀ j q x y, Reduct.read V e (pack A j q x y) ↔ T j q x y := by
  obtain ⟨p,m,f,σ,h⟩ := b
  obtain ⟨e,c⟩ := separate H (query p) (small m) (fresh f) (env H P σ)
  have w : env H P σ 1 = H.omega := by simp [env]
  rw [w] at c
  refine ⟨e,fun i l => (H.numbers i).mpr ((c i).mp l).1,fun j q x y => ?_⟩
  let z := pack A j q x y
  have hz : Mem V z.val H.omega := (H.numbers _).mp z.property
  refine (c z.val).trans ((and_iff_right hz).trans ((read_query H A P p σ j q x y).trans ?_))
  apply h _ _ _ j q x y
  all_goals try simp (disch := omega) [assign,env]
  intro i hi
  simp (disch := omega) only [update_of_ne]

#print axioms projections
#print axioms read_query
#print axioms encode

end OmegaY.PTO.Gap.Thin.EdgeCode
