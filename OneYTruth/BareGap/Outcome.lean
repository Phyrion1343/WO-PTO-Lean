import OneYTruth.BareGap.Engine

/-! Recovering a real complement and converting a refutation to a
challenge program. These two formulas have fixed depth. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Engine
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Engine D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


theorem Live.both (l : N.Live b (n+4) w) (ok : D.ok w v)
    (h : D.has w true v (p.both q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      D.has u true (f.act v) p ∧ D.has u true (f.act v) q := by
  obtain ⟨_,_,a,j,e⟩ := l.notPos ok h
  obtain ⟨_,_,c,k,y,z⟩ := j.negArrow (a.ok ok) e
  obtain ⟨_,_,t,g,d⟩ := k.notNeg (c.ok (a.ok ok)) z
  exact ⟨_,_,(a.trans c).trans t,g,t.has (c.ok (a.ok ok)) y,d⟩

theorem Live.witness (l : N.Live b (n+4) w) (ok : D.ok w v)
    (h : D.has w true v (F.ex s i p)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      ∃ x, D.name u s x ∧ D.has u true (put (f.act v) s i x) p := by
  obtain ⟨_,_,a,j,e⟩ := l.notPos ok h
  obtain ⟨_,_,c,k,x,hx,z⟩ := j.negAll (a.ok ok) e
  have ok' := c.ok (a.ok ok)
  obtain ⟨_,_,t,g,d⟩ := k.notNeg (N.write ok' hx _) z
  rw [moved] at d
  exact ⟨_,_,(a.trans c).trans t,g,_,t.name ok' hx,d⟩

theorem Live.force (size : p.shape.depth ≤ N.cap) (l : N.Live true (n+1) w) (ok : D.ok w v)
    (h : ∀ u f, N.Move true w u f → N.Live true n u →
      D.has u false (f.act v) p → D.win u) :
    ∃ u f, N.Move true w u f ∧ N.Live true n u ∧ D.has u true (f.act v) p := by
  by_contra no
  obtain ⟨u,f,a,j,t⟩ := l.budgeted ok false p trivial size
    (fun u f a j z => (no ⟨u,f,a,j,z⟩).elim)
  exact j.loss (h u f a j t)

def dual : F K r m := F.all .num 0 ((F.atom (.mem 0 1)).iff (mem 0).neg)

structure Dual (N : Engine D P) (w : W) (v : Vals R O) : Prop where
  ok : D.ok w v
  ext : v.real 0 = N.outside
  info : D.has w true v dual

variable {u : W} {f : Ren R O} {v' : Vals R O} {x : ℕ}

theorem Dual.push (a : N.Dual w v) (z : D.Push w u f) (e : f.real N.outside = N.outside) :
    N.Dual u (f.act v) :=
  ⟨z.ok a.ok,congrArg f.real a.ext |>.trans e,z.has a.ok a.info⟩

theorem Dual.move (a : N.Dual w v) (z : N.Move true w u f) : N.Dual u (f.act v) :=
  a.push z.toPush (z.stable rfl)

theorem Dual.make (a : N.Dual w v) (l : N.Live true (n+8) w)
    (e : v'.real 0 = v.real 1) (h : D.has w false v' (mem i)) :
    ∃ u f, N.Move true w u f ∧ N.Live true n u ∧ N.ticket u (v'.num i) := by
  let vx := put v .num 0 (v'.num i)
  have ok : D.ok w vx := N.write a.ok (N.num _ _) _
  have hm : D.has w false vx (.atom (.mem 0 1)) :=
    N.member (by simp [vx,put]) e h
  obtain ⟨_,_,z,j,b⟩ := l.inst a.ok a.info (N.num _ (v'.num i))
  obtain ⟨_,_,c,k,_,r⟩ := j.both (z.ok ok) b
  have m := z.trans c
  obtain ⟨_,_,t,g,y|y⟩ := k.arrow (m.ok ok) r
  · obtain ⟨_,_,s,d,hp⟩ := g.notNeg ((m.trans t).ok ok) y
    have mt := (m.trans t).trans s
    have ht := N.readTicket (mt.ok ok) (j := 0) (a.move mt).ext hp
    exact ⟨_,_,mt,d,by simpa [vx,put,Ren.act] using ht⟩
  exact (g.loss (N.invoke ((m.trans t).ok ok) ((m.trans t).has ok hm) y)).elim

theorem Dual.clash (a : N.Dual w v) (l : N.Live true 9 w)
    (e : v'.real 0 = v.real 1) (h : D.has w true v' (mem i))
    (tk : N.ticket w (v'.num i)) : False := by
  let vx := put v .num 0 (v'.num i)
  have ok : D.ok w vx := N.write a.ok (N.num _ _) _
  have hm : D.has w true vx (.atom (.mem 0 1)) :=
    N.member (by simp [vx,put]) e h
  obtain ⟨_,_,z,j,b⟩ := l.inst a.ok a.info (N.num _ (v'.num i))
  obtain ⟨_,_,c,k,r,_⟩ := j.both (z.ok ok) b
  have m := z.trans c
  obtain ⟨_,_,t,g,y|y⟩ := k.arrow (m.ok ok) r
  · exact g.loss (N.invoke ((m.trans t).ok ok) y ((m.trans t).has ok hm))
  obtain ⟨_,_,s,d,hp⟩ := g.notPos ((m.trans t).ok ok) y
  have mt := (m.trans t).trans s
  exact d.loss (N.issue (mt.ok ok) (j := 0) (i := 0) (a.move mt).ext
    (by simpa [vx,put,Ren.act] using mt.keep rfl _ tk) d.cost hp)

end Engine
end OmegaY.PTO.Gap.Comp


namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Engine
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Engine D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}

variable {Q : Presentation} {M : Engine D Q.lt} {v' : Vals R O}

theorem Dual.predecessor (a : M.Dual w v) (l : M.Live true 24 w)
    (ok : D.ok w v') (e : v'.real 0 = v.real 1)
    (p : D.has w true v' (premise (indexOf Q.index)))
    (y : ℕ) (lt : Q.lt y (v'.num 0)) (tk : M.ticket w y) : False := by
  have oy := M.write ok (M.num _ y) 1
  obtain ⟨_,_,z,j,b⟩ := l.univYes
    (p := arr (.atom (.test (indexOf Q.index) 1 0)) (mem 1)) ok p (M.num _ y)
  obtain ⟨_,_,c,k,h|h⟩ := j.arrYes (z.ok oy) b
  · refine k.loss (M.yes (.test _ _ _) ?_ (c.ok (z.ok oy)) (k.start 1).cost h)
    simpa [standard_order,Ren.act,put] using lt
  have m := z.trans c
  apply (a.move m).clash k _ h
  · simpa [put,Ren.act] using m.keep rfl _ tk
  simp [Ren.act,chain,put,e]

theorem Dual.descend (a : M.Dual w v) (l : M.Live true 47 w)
    (ok : D.ok w v') (e : v'.real 0 = v.real 1)
    (p : D.has w false v' (progress (indexOf Q.index))) : False := by
  obtain ⟨_,_,z,j,x,hx,b⟩ := l.univNo
    (p := arr (premise (indexOf Q.index)) (mem 0)) ok p
  have ox := M.write (z.ok ok) hx 0
  obtain ⟨_,_,c,k,t,h⟩ := j.arrNo ox b
  have m := z.trans c
  obtain ⟨_,_,s,d,tk⟩ := (a.move m).make k (by simp [Ren.act,chain,put,e]) h
  have ms := m.trans s
  apply d.loss
  apply M.ask (n := 24) tk d.cost
  intro y lt u f push eq pay ytk
  by_contra loss
  exact ((a.move ms).push push eq).predecessor ⟨pay,loss⟩
    (push.ok (s.ok (c.ok ox))) (by simp [Ren.act,chain,put,e])
    (push.has (s.ok (c.ok ox)) (s.has (c.ok ox) t)) y lt ytk

theorem Dual.applyInd (a : M.Dual w v) (l : M.Live true 62 w)
    (ok : D.ok w v') (p : D.has w true v' (induction (indexOf Q.index)))
    {x : ℕ} (tk : M.ticket w x) : False := by
  have name := M.read a.ok .set 1
  have ox := M.write ok name 0
  obtain ⟨_,_,z,j,b⟩ := l.univYes
    (p := arr (progress (indexOf Q.index)) total) ok p name
  obtain ⟨_,_,c,k,h|h⟩ := j.arrYes (z.ok ox) b
  · exact (a.move (z.trans c)).descend k (c.ok (z.ok ox))
      (congrArg (chain _ _).real (by simp [put,get])) h
  have m := z.trans c
  obtain ⟨_,_,s,d,t⟩ := k.univYes (p := mem 0) (m.ok ox) h (M.num _ x)
  have ms := m.trans s
  refine (a.move ms).clash (d.lower (by decide)) ?_ t ?_
  · simp [Ren.act,chain,put,get]
  simpa [Ren.act,put] using ms.keep rfl _ tk

end Engine
end OmegaY.PTO.Gap.Comp


namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Engine
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Engine D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


variable {Q : Presentation} (M : Engine D Q.lt)

include M in
theorem target (comp : D.supplies (F.compre 0 1 (F.atom (.mem 0 0)).neg))
    (d : D.contradiction (Aux.target Q)) :
    ∃ n, ∀ w v x, D.pay n w → D.ok w v → M.ticket w x → D.win w := by
  obtain ⟨i,hi⟩ := d
  obtain ⟨j,hj⟩ := comp
  refine ⟨i+j+68,?_⟩
  intro w v x pay ok tk
  by_contra loss
  have l : M.Live true (i+j+68) w := ⟨pay,loss⟩
  have ov := M.sub ok (Env.read 0)
  obtain ⟨u,f,a,k,ti⟩ := l.force (p := induction (indexOf Q.index)) (le_trans (by exact Nat.le_of_ble_eq_true rfl) M.room) ov (by
    intro u f a k h
    apply hi u (f.act v) (M.lower (by omega) k.cost) (a.ok ok)
    simp only [Aux.target,List.mem_singleton]
    rintro _ rfl
    exact h)
  have vo := M.write (a.ok ok) (M.ext _ ) 0
  obtain ⟨_,g,c,r,y⟩ := k.force (p := F.ex .set 1 dual) (le_trans (by exact Nat.le_of_ble_eq_true rfl) M.room) vo (by
    intro t g c r h
    exact hj _ _ (M.lower (by omega) r.cost) (c.ok vo) h)
  obtain ⟨t,b,s,m,o,no,e⟩ := r.witness (c.ok vo) y
  have z : M.Dual t (put (b.act (g.act (put (f.act v) .set 0 M.outside))) .set 1 o) :=
    ⟨M.write (s.ok (c.ok vo)) no 1,by simp [put,Ren.act,c.stable rfl,s.stable rfl],e⟩
  exact z.applyInd (m.lower (by omega)) (s.ok (c.ok (a.ok ov)))
    (s.has (c.ok (a.ok ov)) (c.has (a.ok ov) ti)) (((a.trans c).trans s).keep rfl _ tk)

#print axioms target
end Engine
end OmegaY.PTO.Gap.Comp


namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Engine
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Engine D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


def Propositional : F K r m → Prop
  | .atom _ => True
  | .imp p q => Propositional p ∧ Propositional q
  | .all _ _ _ => False

def expense : F K r m → ℕ
  | .imp p q => expense p + expense q + 2
  | _ => 0

def Trace (D : Data K r m R O W) (w : W) (v : Vals R O) : F K r m → Bool → Prop
  | .atom a,d => D.has w d v (.atom a)
  | .imp p q,false => Trace D w v p true ∧ Trace D w v q false
  | .imp p q,true => Trace D w v p false ∨ Trace D w v q true
  | .all _ _ _,_ => False

theorem trace_move {u : W} {f : Ren R O} (a : D.Push w u f) (ok : D.ok w v)
    (t : Trace D w v p d) : Trace D u (f.act v) p d := by
  induction p generalizing d with
  | atom x => exact a.has ok (show D.has _ _ _ (.atom x) from t)
  | all => exact t
  | imp p q ih jh =>
    cases d <;> simp only [Trace] at t ⊢
    · exact ⟨ih t.1,jh t.2⟩
    exact t.imp (fun z => ih z) (fun z => jh z)

theorem trace_real (B : Frame K r m ℕ R O)
    (sem : ∀ a d, D.has w d v (.atom a) → Claim.Signed d (B.atom v a))
    (t : Trace D w v p d) : Claim.Signed d (B.holds v p) := by
  induction p generalizing d with
  | atom x => exact sem x d t
  | all => exact False.elim t
  | imp p q ih jh =>
    cases d <;> simp only [Trace] at t
    · exact Claim.neg.mpr fun z => Claim.neg.mp (jh t.2) (z (Claim.pos.mp (ih t.1)))
    refine Claim.pos.mpr fun z => ?_
    rcases t with h | h
    · exact (Claim.neg.mp (ih h) z).elim
    exact Claim.pos.mp (jh h)

theorem Live.trace (ok : D.ok w v) (l : N.Live true (n+expense p) w)
    (pl : Propositional p) (h : D.has w d v p) :
    ∃ u f, N.Move true w u f ∧ N.Live true n u ∧ Trace D u (f.act v) p d := by
  induction p generalizing d w n v with
  | atom a =>
    exact ⟨w,⟨id,id⟩,⟨⟨fun z => z,fun _ z => z⟩,fun _ => rfl,fun _ _ z => z⟩,l,h⟩
  | all => exact False.elim pl
  | imp p q ih jh =>
    rw [expense,← Nat.add_assoc,← Nat.add_assoc] at l
    rw [Propositional] at pl
    cases d
    · obtain ⟨_,_,a,k,hp,hq⟩ := l.negArrow ok h
      have i := k.lower (Nat.le_succ _)
      rw [Nat.add_right_comm] at i
      obtain ⟨_,_,c,j,t⟩ := ih (a.ok ok) i pl.1 hp
      obtain ⟨_,_,s,r,e⟩ := jh (c.ok (a.ok ok)) j pl.2 (c.has (a.ok ok) hq)
      refine ⟨_,_,(a.trans c).trans s,r,?_⟩
      rw [Trace]
      have moved := trace_move s.toPush (c.ok (a.ok ok)) t
      exact ⟨moved,e⟩
    obtain ⟨_,_,a,k,hp|hq⟩ := l.arrow ok h
    · obtain ⟨_,_,c,j,t⟩ := ih (a.ok ok)
        (k.lower (Nat.le_add_right (n + expense p) _)) pl.1 hp
      refine ⟨_,_,a.trans c,j,?_⟩
      rw [Trace]
      exact .inl t
    obtain ⟨_,_,c,j,t⟩ := jh (a.ok ok) (k.lower (show n + expense q ≤ _ by omega)) pl.2 hq
    refine ⟨_,_,a.trans c,j,?_⟩
    rw [Trace]
    exact .inr t
end Engine
end OmegaY.PTO.Gap.Comp


namespace OmegaY.PTO.Gap.Comp
open Aux Function Engine
variable {K r m : ℕ} {X R : Type} [LinearOrder X]

def ValidLaw (p : F K r m) := ∀ {R X : Type} [LinearOrder X] (B : Frame K r m ℕ R X),
  B.eqN = Eq → B.eqO = Eq → B.lt = (· < ·) → B.valid p

def BasicLaw (p : F K r m) := Propositional p ∧ ValidLaw p

theorem prop_bundle {n : ℕ} (p : Fin n → F K r m) (h : ∀ i, Propositional (p i)) :
    Propositional (F.bundle p) := by
  have aux (l : List (F K r m)) (a : ∀ x ∈ l, Propositional x) :
      Propositional (l.foldr F.both F.bot.neg) := by
    induction l with
    | nil => exact ⟨trivial,trivial⟩
    | cons x l ih =>
      exact ⟨⟨a _ List.mem_cons_self,ih (fun _ z => a _ (List.mem_cons_of_mem _ z)),trivial⟩,trivial⟩
  apply aux
  simpa using h

theorem calls_basic (j : Fin r) (u w : Keys K ℕ) (a b : Vars m)
    (e : a.real = b.real) : BasicLaw (F.congrCall j u w a b) := by
  constructor
  · unfold F.congrCall
    refine ⟨prop_bundle _ (fun _ => trivial),prop_bundle _ (fun _ => trivial),
      prop_bundle _ (fun _ => trivial),?_⟩
    simp [F.iff,F.both,F.neg,F.bot,Propositional]
  intro R X _ B en eo _ v
  unfold F.congrCall
  change B.holds v (F.bundle _) → B.holds v (F.bundle _) → B.holds v (F.bundle _) →
    B.holds v (F.iff _ _)
  intro hu hn ho
  rw [F.bundle_real] at hu hn ho
  simp only [Frame.holds,Frame.atom,en,eo] at hu hn ho
  have key : v.ord ∘ u = v.ord ∘ w := funext hu
  have args : v.arg a = v.arg b := by
    unfold Val.arg
    rw [e,show v.num ∘ a.num = v.num ∘ b.num from funext hn,
      show v.ord ∘ a.ord = v.ord ∘ b.ord from funext ho]
  rw [F.holds_iff]
  simp only [Frame.holds,Frame.atom,args,key]

theorem base_split {p : F K r m} (h : Law p) :
    BasicLaw p ∨ ∃ i j : ℕ, i ≠ j ∧ p = F.ex .ord j (.atom (.below i j)) := by
  cases h with
  | later i j ne => exact .inr ⟨_,_,ne,rfl⟩
  | calls j u w a b e => exact .inl (calls_basic j u w a b e)
  | _ =>
    left
    constructor
    · simp [F.either,F.both,F.iff,F.neg,F.bot,Propositional]
    intro R X _ B en eo el v
    simp only [F.either_real,F.holds_neg,F.holds_iff,Frame.holds,Frame.atom,en,eo,el]
    all_goals first
    | exact lt_trichotomy _ _
    | exact lt_irrefl _
    | exact fun a b => lt_trans a b
    | grind

end OmegaY.PTO.Gap.Comp
