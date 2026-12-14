import OneYTruth.Gap.AuxOrdinal
import OneYTruth.Gap.Rank

/-! The first actual recursive body of the auxiliary signature. A
single real names the predecessor graph, simultaneously for all graphs.
The otherwise unused ordinal parameter is passed through unaltered.
The equation need only be applied to diagonal stages. -/
namespace OmegaY.PTO.Gap.Aux.Ranking
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}
  {B : Frame K (r+1) (m+1) N R O} {S : Signature K (r+1) (m+1)}

def edge (X x y : ℕ) : F K (r+1) (m+1) :=
  let z := x+y+1
  F.ex .num z ((F.atom (.test Raw.fstIndex z x)).both
    ((F.atom (.test Raw.sndIndex z y)).both (.atom (.mem z X))))

def args (X x d : ℕ) : Vars (m+1) := ⟨fun _ => x,fun _ => X,fun _ => d⟩

def pred (X x d a : ℕ) : F K (r+1) (m+1) :=
  .atom (.call 0 (fun _ => a) (args X x d))

def body (K r m : ℕ) : F K (r+1) (m+1) :=
  .all .num 1 (.imp (edge 0 1 0)
    (F.ex .ord (K+2) (pred 0 1 (K+1) (K+2))))

theorem earlier (K r m : ℕ) : Continuations.earlierSymbols 0 (body K r m).shape := by
  simp [body,pred,edge,F.ex,F.both,F.neg,F.bot,F.shape,Continuations.earlierSymbols]

theorem clean (K r m : ℕ) : (body K r m).clean := by
  simp [body,pred,edge,F.ex,F.both,F.neg,F.bot,F.clean]

theorem closed (K r m : ℕ) (s : Kind) (i : ℕ) (t : (body K r m).free s i) :
    i < (if s = .ord then K+1+(m+1) else m+1) := by
  cases s <;> simp [body,edge,pred,args,F.free,F.neg,F.ex,F.both,F.bot,Atom.used] at t ⊢ <;>
    grind

def reach (B : Frame K (r+1) (m+1) N R O) (d : O) (X : R) (a : O) (x : N) :=
  B.rel 0 (fun _ => a) ⟨fun _ => x,fun _ => X,fun _ => d⟩

theorem read_edge (A : Raw B.test) (v : Val N R O) (X x y : ℕ) :
    B.holds v (edge X x y) ↔ B.mem (A.pair (v.num x) (v.num y)) (v.real X) := by
  simp (disch := omega) only [edge,F.ex_num,F.holds_both,Frame.holds,Frame.atom,update_self,
    update_of_ne,A.fst_graph,A.snd_graph]
  constructor
  · rintro ⟨z,e,f,h⟩
    rwa [e,f,A.pair_unpair]
  exact fun h => ⟨_,(A.left_pair _ _).symm,(A.right_pair _ _).symm,h⟩

theorem guard_edge (X x y : ℕ) :
    (edge X x y : F K (r+1) (m+1)).guarded 0 (keys K) = edge X x y := rfl

variable [LinearOrder O] (h : Good B S)
include h

theorem diagonal (a : O) : B.legal (fun _ => a) :=
  fun _ _ _ => .inr ((h.o _ _).mpr rfl)

theorem diag_prior (a b : O) : B.earlier (fun _ => a) (fun _ => b) ↔ a < b := by
  constructor
  · rintro ⟨_,_,e⟩
    exact (h.lt _ _).mp e
  exact fun e => ⟨0,fun j l => (Fin.not_lt_zero j l).elim,(h.lt _ _).mpr e⟩

theorem rule (first : S.body 0 = body K r m) (A : Raw B.test)
    (d : O) (X : R) (a : O) (x : N) :
    reach B d X a x ↔ ∀ y, B.mem (A.pair y x) X → ∃ b, b < a ∧ reach B d X b y := by
  let g := fun i => if i ≤ K then a else d
  let v : Val N R O := ⟨fun _ => x,fun _ => X,g⟩
  have e := h.sat _ (Axiom.recurs 0) v
  have key : v.ord ∘ keys K = fun _ => a := by
    ext i
    simp [v,keys,g,show i.val ≤ K by omega]
  have arg : v.arg (params K (m+1)) =
      (⟨fun _ => x,fun _ => X,fun _ => d⟩ : Args (m+1) N R O) := by
    simp [Val.arg,params,v,g,comp_def]
    funext i
    exact if_neg (by omega)
  have prev (b : O) : update g (K+2) b ∘ keys K = fun _ => a := by
    ext i
    simp (disch := omega) [keys,g,update_of_ne,show i.val ≤ K by omega]
  rw [first,F.recursion,F.holds_iff,F.holds_both,Frame.holds,Frame.atom,key,arg,
    Frame.holds,Frame.atom,key,and_iff_right (diagonal h _)] at e
  refine e.trans ?_
  change B.holds v (.all .num 1 (.imp (edge 0 1 0)
    (F.ex .ord (K+2) ((F.atom (.past (fun _ => K+2) (keys K))).both
      (pred 0 1 (K+1) (K+2)))))) ↔ _
  rw [Frame.holds]
  refine forall_congr' fun y => ?_
  rw [Frame.holds,read_edge A,F.ex_ord]
  simp only [v,update_of_ne (by decide : (0:ℕ) ≠ 1),update_self]
  refine imp_congr Iff.rfl (exists_congr fun b => ?_)
  have eq : update g (K+2) b ∘ (fun _ : Fin (K+1) => K+2) = fun _ => b := by
    ext; simp
  rw [F.holds_both,Frame.holds,Frame.atom,eq,prev,diag_prior h,
    and_iff_right (diagonal h _)]
  simp [pred,Frame.holds,Frame.atom,Val.arg,args,g,comp_def,reach]

#print axioms closed
#print axioms rule
end OmegaY.PTO.Gap.Aux.Ranking
