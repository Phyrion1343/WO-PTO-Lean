import OneYTruth.BareGap.Recur

/-! Start the bounded computation at a finite-width endpoint. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Aux.Joint
noncomputable def initial (T : Kit D r m) (x : ℕ) : T.State where
  b := T.B.W.E
  points := {T.B.W.p,T.B.sep}
  ord := ∅
  slot := fun _ _ => T.B.W.p
  tickets := {x}
  middle := by simp
  below := by
    intro a h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact T.B.W.lt
    · exact T.B.first.trans T.B.W.lt
  first := by simp
  inside := by simp
  active := by simp
  high := by simp
  across := by simp


theorem initial_pay (T : Kit D r m) (x n : ℕ) : Budget (T.initial x) (cap D+1) n :=
  .inr ⟨T.B.W.p,⟨⟨T.B.first,by simp [initial]⟩,by simp [initial]⟩,⟨by omega,T.B.start.less (by omega)⟩⟩

variable [WellFoundedLT (Dot (r+1) m)]

theorem baseSupplies (T : Kit D r m) (p : F 0 r 3) (h : p ∈ baseTheory 0 r 3)
    (_sz : p.shape.depth ≤ T.rules.cap) : T.data.supplies p := by
  change BaseAx p at h
  cases h with
  | law h => exact laws T.engine h
  | arithmetic h => exact T.engine.arithmetic h
  | natInd => exact Engine.natInd (N:=T.engine)
  | comprehension i j p h => exact T.comprehension i j p h

theorem supplies (T : Kit D r m) (p : F 0 r 3) (h : p ∈ Sparse.stepTheory T.sig)
    (sz : p.shape.depth ≤ T.rules.cap) : T.data.supplies p := by
  change Sparse.StepAx T.sig p at h
  cases h with
  | basic h => exact T.baseSupplies p h sz
  | bounded n x y p e l => exact T.bounded n x y p e l
  | supplied i => exact T.supplied i
  | repeatAt i => exact T.again i

theorem start (T : Kit D r m) (Q : Presentation) (eq : T.P = Q.lt)
    (c : T.data.contradiction (Aux.target Q)) (x : ℕ) : Answer Q.lt T.B.W.E {x} := by
  have b := T.comprehension 0 1 (F.atom (.mem 0 0)).neg (by
    simp [F.neg,F.bot,F.free,Atom.used])
  let N : Engine T.data Q.lt := eq ▸ T.engine
  obtain ⟨n,a⟩ := Engine.target N b c
  obtain ⟨u,f,z,step⟩ := spawn T.pos (Nat.succ_pos (cap D)) (T.initial_pay x (n+1))
  let v : Store 0 r 3 (Dot (r+1) m) := ⟨fun _ => 0,fun _ => .outside,fun _ => z⟩
  have ok : Ready u u.b v := by
    intro s i
    cases s with
    | num | set => trivial
    | ord => exact ⟨step.new,u.below _ (World.ordinal step.new).mem⟩
  have tk : N.ticket u x := by
    have h : T.engine.ticket u x := by
      change x ∈ u.tickets
      rw [← step.eq]
      exact Set.mem_singleton _
    have transfer (P : ℕ → ℕ → Prop) (e : T.P = P) :
        (show Engine T.data P from e ▸ T.engine).ticket u x := by
      cases e
      exact h
    exact transfer _ eq
  rw [← eq]
  exact raised step (a _ v x step.pay ok tk)



end Kit

end OmegaY.PTO.Gap.Comp.Plane
