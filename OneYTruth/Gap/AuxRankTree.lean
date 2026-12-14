import OneYTruth.Gap.AuxRankTotal

/-! Bisimulation preserves all stages of the diagonal recursion.
No choice of a unique representative of a Henkin real is used. -/
namespace OmegaY.PTO.Gap.Aux.Ranking
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}
  {B : Frame K (r+1) (m+1) N R O} {S : Signature K (r+1) (m+1)}

open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {A : SetTree.Arithmetic B.test B.sets}
  [LinearOrder O] (h : Good B S) (first : S.body 0 = body K r m)

include h
theorem test (A : SetTree.Arithmetic B.test B.sets) (X Y : R) (d f : O)
    (c : SetTree.R B.sets) :
    B.sets (fun i => ∀ j, Edge A c i j → ∀ a, reach B d X a i → reach B f Y a j) := by
  obtain ⟨Z,e⟩ := exists_name (B:=B) c
  let v : Val N R O := ⟨fun _ => A.raw.zero,fun i => if i = 0 then X else if i = 1 then Y else Z,
    fun i => if i = 1 then d else f⟩
  let q : F K (r+1) (m+1) := .all .num 1 (.imp (edge 2 0 1)
    (.all .ord 0 (.imp (pred 0 0 1 0) (pred 1 1 2 0))))
  have u := h.comp v 0 3 q (by
    simp [q,edge,pred,F.both,F.bot,F.neg,F.ex,F.free,Atom.used,args])
  suffices w : (fun i => B.holds {v with num := update v.num 0 i} q) =
      (fun i => ∀ j, Edge A c i j → ∀ a, reach B d X a i → reach B f Y a j) by
    rw [← w]
    exact u
  funext i
  apply propext
  simp only [q,Frame.holds,read_edge A.raw,read_pred]
  simp [v,Edge,named e]

include first
theorem simulate {g t : Diagram A} {X Y : R} (e : names B g.rel X) (z : names B t.rel Y)
    (d f : O) (c : SetTree.R B.sets) (b : Bisim g t (Edge A c)) (i j : N) (l : Edge A c i j) :
    ∀ a, reach B d X a i → reach B f Y a j := by
  refine g.ind _ (test h A X Y d f c) ?_ i j l
  intro u ih v m a p
  rw [rule h first A.raw] at p ⊢
  intro y b'
  obtain ⟨x,q,r⟩ := (b _ _ m).2 y ((named z _).mp b')
  obtain ⟨o,lt,s⟩ := p _ ((named e _).mpr q)
  exact ⟨o,lt,ih x q y r o s⟩

theorem invariant {p q : Point A} {X Y : R} (e : names B p.graph.rel X) (z : names B q.graph.rel Y)
    (d f : O) (m : Same p q) (a : O) :
    reach B d X a p.root ↔ reach B f Y a q.root := by
  obtain ⟨c,l,t⟩ := m
  obtain ⟨c',l',t'⟩ := (show Same p q from ⟨c,l,t⟩).symm
  exact ⟨simulate h first e z d f c l _ _ t a,simulate h first z e f d c' l' _ _ t' a⟩

def fits (d : O) (u : Obj A) (a : O) :=
  ∃ p : Point A, elem p = u ∧ ∃ X, names B p.graph.rel X ∧ reach B d X a p.root

theorem fits_iff {p : Point A} {X : R} (e : names B p.graph.rel X) (d a : O) :
    fits d (elem p) a ↔ reach B d X a p.root := by
  constructor
  · rintro ⟨q,m,Y,z,l⟩
    exact (invariant h first z e d d (SetTree.elem_eq.mp m) a).mp l
  exact fun t => ⟨p,rfl,X,e,t⟩

theorem has_rank (d : O) (u : Obj A) :
    ∃ a, fits d u a ∧ ∀ b, fits d u b → a ≤ b := by
  obtain ⟨p,rfl⟩ := SetTree.points u
  obtain ⟨X,e⟩ := exists_name (B:=B) p.graph.rel
  simp only [fits_iff h first e]
  exact minimum h first p e d

noncomputable def rank (h : Good B S) (first : S.body 0 = body K r m) (d : O) (u : Obj A) : O :=
  (has_rank h first d u).choose

theorem rank_iff {p : Point A} {X : R} (e : names B p.graph.rel X) (d a : O) :
    rank h first d (elem p) = a ↔
      reach B d X a p.root ∧ ∀ b, reach B d X b p.root → a ≤ b := by
  have l : fits d (elem p) (rank h first d (elem p)) ∧
      ∀ b, fits d (elem p) b → rank h first d (elem p) ≤ b :=
    (has_rank h first d (elem p)).choose_spec
  simp only [fits_iff h first e] at l
  constructor
  · rintro rfl
    exact l
  exact fun t => le_antisymm (l.2 _ t.1) (t.2 _ l.1)

theorem descend (d : O) {u v : Obj A} (m : SetTree.mem u v) :
    rank h first d u < rank h first d v := by
  obtain ⟨p,rfl,x,l,rfl⟩ := m
  obtain ⟨X,e⟩ := exists_name (B:=B) p.graph.rel
  have a := ((rank_iff h first e d _).mp rfl).1
  obtain ⟨b,n,t⟩ := (rule h first A.raw _ _ _ _).mp a _ ((named e _).mpr l)
  exact (((rank_iff h first (p:=SetTree.child p x) e d _).mp rfl).2 _ t).trans_lt n

#print axioms invariant
#print axioms descend
end OmegaY.PTO.Gap.Aux.Ranking
