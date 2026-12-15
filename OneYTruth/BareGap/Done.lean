import OneYTruth.Gap.RowRecStages
import OneYTruth.BareGap.Plan
import OneYTruth.BareGap.OldTable

/-! Induction within a single local packet, along the model's own ordinals. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

open PacketTower (Family)
variable {c i j k u z g t : U} {L : U → U} {m : ℕ} {b : Fin r} {q x y : Axis H}

def moving (b : Fin r) (x : Axis H) : Addr H r := ⟨a H,b,fun _ => x⟩

theorem as_moving {s : Addr H r} (e : s.target = a H) :
    s = moving s.band (s.digits 0) := by
  have p : s.digits = fun _ => s.digits 0 := funext fun i => congrArg s.digits (Subsingleton.elim i 0)
  exact congrArg₂ (fun v y => RowRec.Index.mk v s.band y) e p

theorem moving_var (b : Fin r) {x : X → Axis H} (t : Point H Γ x) :
    Var H Γ (fun w => moving b (x w)) :=
  ⟨Eval.constAxis _,fun j => Def.constProp H.height (b = j),fun _ => t⟩

theorem Limit.up (M : HeadData V) (o : Head.Ord V c) (mi : Mem V i c)
    (lim : Limit V i) (m : Mem V u i) (v₀ : Mem V j c)
    (h : Levels.Before V u j) : Mem V j i := by
  obtain ⟨w,mw,f⟩ := lim.succ M (PairLex.member_ord o mi) m
  have cw := o.1 _ mi _ mw
  have e : w = j := HeadClock.compareIn M o cw v₀ (by
    intro l
    rcases h.2 _ l with a|rfl
    · exact irreflexive M _ (o.2 _ cw _ f.1 _ a)
    exact irreflexive M _ f.1) (by
    intro l
    rcases f.2 _ l with a|rfl
    · exact irreflexive M _ (o.2 _ v₀ _ h.1 _ a)
    exact irreflexive M _ h.1)
  exact e ▸ mw

namespace Plan
variable (S : Plan H b.val q.val c)

def Done (d : ℕ) (A : Raw (Tests V)) (L : U → U) (x : Axis H) :=
  ∃ i, Mem V i c ∧ S.Tick x.val i ∧
    ∃ j, Mem V j c ∧ Levels.Before V i j ∧
    ∃ k, Mem V k c ∧ Levels.Before V j k ∧ Has d A (L k) (moving b x)

theorem done_small (F : Family V c g z L)
    (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A)) (d : ℕ) :
    Def V {Axis.val} (S.Done d A L) := by
  let Γ : Set (Axis H → U) := {Axis.val}
  have a : Term Γ Axis.val := .inl rfl
  let m := Map.fst Γ (id : U → U)
  let n := Map.fst (up Γ (id : U → U)) (id : U → U)
  let r := Map.fst (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let o := Map.fst (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  let α := Term.snd Γ (id : U → U)
  let β := Term.snd (up Γ (id : U → U)) (id : U → U)
  let γ := Term.snd (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let δ := Term.snd (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  have w := PacketTower.exists_mem (Term.const c) ((S.small (m.term a) α).and
    (PacketTower.exists_mem (Term.const c) ((before_small (n.term α) β).and
    (PacketTower.exists_mem (Term.const c) ((before_small (r.term β) γ).and
    (PacketTower.atLevel H g γ
      (has_def P D d δ (moving_var b (Eval.axis (((m.trans n).trans (r.trans o)).term a))))))))))
  apply w.congr
  intro x
  constructor
  · rintro ⟨i,mi,l,j,mj,p,k,mk,v,a,h,y⟩
    exact ⟨i,mi,l,j,mj,p,k,mk,v,(F.iff (.inl mk)).mp h ▸ y⟩
  rintro ⟨i,mi,l,j,mj,p,k,mk,v,y⟩
  exact ⟨i,mi,l,j,mj,p,k,mk,v,_,(F.iff (.inl mk)).mpr rfl,y⟩

theorem earlier_graph (F : Family V c g z L) (e : S.Tick x.val i) (l : y < x)
    (p : S.Done d A L y) : Has d A (L i) (moving b y) := by
  obtain ⟨u,_,h,j,mj,a,k,mk,f,w⟩ := p
  obtain ⟨lim,_,m⟩ := S.lim e
  have v := lim.up H F.run.1 m (S.inc h e l) mj a
  exact w.lift (F.nested H _ _ (lim.up H F.run.1 m v mk f) (.inl m))

end Plan

def Witness (d : ℕ) (A : Raw (Tests V)) (b : Fin r) (q : Axis H) :=
  ∃ c g z, Clock V H.height H.omega (b.val+1) q.val c ∧ Levels.History.Runs V c g z ∧
    Has d A z (moving b q)

theorem nested_history (F : Family V c g z L) {b' : Fin r}
    (S : Plan H b.val q.val c) (e : S.Tick x.val i) (lt : b' < b)
    (p : Witness d A b' y) : Has d A (L i) (moving b' y) := by
  obtain ⟨t,k,u,h,r,w⟩ := p
  have mi := (S.lim e).2.2
  have mt := S.prev e lt h
  obtain ⟨v,a,rr⟩ := r.2.2.2.2
  have same := Levels.History.coherent H r F.run (.inr rfl) (.inl (F.run.1.1 _ mi _ mt))
  have l := F.unique ((same _ _ _).mp rr)
  rw [l] at w
  exact w.lift (F.nested H _ _ mt (.inl mi))

#print axioms Plan.done_small
#print axioms nested_history

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
