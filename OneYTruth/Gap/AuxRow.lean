import OneYTruth.Gap.AuxJoint
import OneYTruth.Gap.AuxRankDef

/-! The old-record query is existential over names of the data. The
same query is used in the body and in the extracted solution. Thus no
external axiom of choice for internal lists of representatives is needed. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}


namespace Joint
open SetTree (Obj Point elem)
variable {B : Frame K 2 (m+1) N R O} {p : F K 2 (m+1)} [LinearOrder O]
  {A : SetTree.Arithmetic B.test B.sets}

def Encodes (u : Obj A) (a : Args (m+1) N R O) (d : O) :=
  ∃ q : Point A, elem q = u ∧ a.num = (fun _ => q.root) ∧ a.real = (fun _ => a.real 0) ∧
    a.ord = (fun _ => d) ∧ Ranking.names B q.graph.rel (a.real 0)

omit [LinearOrder O] in
theorem code (u : Obj A) (d : O) : ∃ a : Args (m+1) N R O, Encodes u a d := by
  obtain ⟨q,rfl⟩ := SetTree.points u
  obtain ⟨X,e⟩ := Ranking.exists_name (B:=B) q.graph.rel
  exact ⟨⟨fun _ => q.root,fun _ => X,fun _ => d⟩,q,rfl,rfl,rfl,rfl,e⟩

def row (B : Frame K 2 (m+1) N R O) {A : SetTree.Arithmetic B.test B.sets}
    (d : O) (t : Lex (Keys K O)) (z : Obj A) :=
  ∃ a, Encodes z a d ∧ B.rel 1 (ofLex t) a

variable (h : Good B (signature p))
include h

theorem prior (u t : Lex (Keys K O)) (z : Obj A) (d : O) :
    row (B.mask 1 (ofLex t)) d u z ↔ u < t ∧ row B d u z := by
  unfold row
  simp only [read h,toLex_ofLex]
  exact ⟨fun ⟨a,c,l,m⟩ => ⟨l,a,c,m⟩,fun ⟨l,a,c,m⟩ => ⟨a,c,l,m⟩⟩

variable {I : Type} [LinearOrder I] (e : I → Lex (Keys K O))
  (inc : StrictMono e) (ok : ∀ i, Monotone (ofLex (e i))) (d : O)
  (step : I → Obj A → (I → Obj A → Prop) → Prop)

def solvesAt (p : F K 2 (m+1)) (B : Frame K 2 (m+1) N R O)
    {A : SetTree.Arithmetic B.test B.sets}
    (e : I → Lex (Keys K O)) (d : O) (step : I → Obj A → (I → Obj A → Prop) → Prop) :=
  ∀ i z a, Encodes z a d →
    let C := B.mask 1 (ofLex (e i))
    C.holds (a.put (ofLex (e i))) p ↔ step i z (fun j => row C d (e j))

include inc ok in
theorem solve (l : solvesAt p B e d step) (i : I) (z : Obj A) :
    row B d (e i) z ↔ step i z (Uniform.prev (fun j => row B d (e j)) i) := by
  have past : (fun j => row (B.mask 1 (ofLex (e i))) (A:=A) d (e j)) =
      Uniform.prev (fun j => row B d (e j)) i := by
    funext j w
    exact propext ((prior h (e j) (e i) w d).trans (and_congr inc.lt_iff_lt Iff.rfl))
  rw [← past]
  have eq (a : Args (m+1) N R O) (c : Encodes z a d) :=
    ((equation h (ofLex (e i)) a).trans
      (and_iff_right ((legal h _).mpr (ok i)))).trans (l i z a c)
  constructor
  · rintro ⟨a,c,b⟩
    exact (eq a c).mp b
  intro y
  obtain ⟨a,c⟩ := code (m:=m) z d
  exact ⟨a,c,(eq a c).mpr y⟩

omit [LinearOrder I] in
theorem independent (l : solvesAt p B e d step) (i : I) {z : Obj A}
    {a b : Args (m+1) N R O} (x : Encodes z a d) (y : Encodes z b d) :
    B.rel 1 (ofLex (e i)) a ↔ B.rel 1 (ofLex (e i)) b := by
  rw [equation h,equation h]
  exact and_congr Iff.rfl ((l i z a x).trans (l i z b y).symm)

#print axioms solve
#print axioms independent
end Joint
end OmegaY.PTO.Gap.Aux
