import OneYTruth.BareGap.Meter

/-! The arithmetic fragment with a fixed depth bound. The depth of
each subcall is bounded by the evidence from which it was requested. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Engine
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Engine D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}

def Eval (N : Engine D P) (p : F K r m) (Q : (ℕ → ℕ) → Prop) :=
  ∃ n, ∀ w v, N.finite n w → D.ok w v → ¬ D.win w →
    ∀ d, D.has w d v p → Claim.Signed d (Q v.num)

variable {Q T : (ℕ → ℕ) → Prop}

variable {N} in
theorem Eval.congr (e : N.Eval p Q) (h : ∀ x, Q x ↔ T x) : N.Eval p T := by
  rwa [← show Q = T from funext fun x => propext (h x)]

include N in
theorem atom {a : Atom K r m} (t : ∀ v : Vals R O, NumAtom v a (Q v.num)) :
    N.Eval (.atom a) Q := by
  refine ⟨1,?_⟩
  intro w v c ok l d x
  cases d
  · exact Claim.neg.mpr fun h => l (N.yes (t v) h ok c x)
  exact Claim.pos.mpr (Classical.byContradiction fun h => l (N.no (t v) h ok x))

variable {N}

theorem Eval.imp (a : N.Eval p Q) (b : N.Eval q T) :
    N.Eval (p.imp q) (fun σ => Q σ → T σ) := by
  obtain ⟨n,u⟩ := a
  obtain ⟨m,v⟩ := b
  refine ⟨max n m + 2,?_⟩
  intro w x c ok l d y
  cases d
  · refine Claim.neg.mpr fun g => l ?_
    apply N.allocate true (p.imp q) trivial (N.height y) c ok
    · intro t f a k z
      by_contra r
      have h := a.ok ok
      exact (Claim.neg.mp (v _ _ (N.small (by omega) k) h r false z.2))
        (g (Claim.pos.mp (u _ _ (N.small (by omega) k) h r true z.1)))
    exact fun _ _ a _ z => N.invoke (a.ok ok) (a.has ok y) z
  refine Claim.pos.mpr fun i => Classical.byContradiction fun j => l ?_
  apply N.allocate false p trivial (by
    have e := N.height y; change max p.shape.depth q.shape.depth + 1 ≤ _ at e; omega) c ok
  · intro t f a k z
    have h := a.ok ok
    apply N.allocate false q trivial (by have e := N.height y; change max p.shape.depth q.shape.depth + 1 ≤ _ at e; omega) k h
    · intro t' f' a' k' z'
      by_contra r
      exact j (Claim.pos.mp (v _ _ (N.small (le_max_right _ _) k') (a'.ok h) r true z'))
    exact fun _ _ a' _ z' =>
      N.invoke (a'.ok h) (a'.has h (a.has ok y)) ⟨a'.has h z,z'⟩
  intro t f a k z
  by_contra r
  exact (Claim.neg.mp (u _ _ (N.small (by omega) k) (a.ok ok) r false z)) i

theorem Eval.all (x : ℕ) (a : N.Eval p Q) :
    N.Eval (.all .num x p) (fun σ => ∀ i, Q (update σ x i)) := by
  obtain ⟨n,u⟩ := a
  refine ⟨n+1,?_⟩
  intro w v c ok l d y
  cases d
  · refine Claim.neg.mpr fun g => l ?_
    apply N.allocate true (.all .num x p) trivial (N.height y) c ok
    · rintro t f a k ⟨i,h,z⟩
      by_contra r
      exact (Claim.neg.mp (u _ _ k (N.write (a.ok ok) h x) r false z)) (g i)
    exact fun _ _ a _ z => N.invoke (a.ok ok) (a.has ok y) z
  refine Claim.pos.mpr fun i => Classical.byContradiction fun j => l ?_
  have h := N.write ok (N.num _ i) x
  apply N.allocate false p trivial (by have e := N.height y; change p.shape.depth + 1 ≤ _ at e; omega) c h
  · intro t f a k z
    by_contra r
    exact j (Claim.pos.mp (u _ _ k (a.ok h) r true z))
  exact fun _ _ a _ z => N.invoke (a.ok ok) (a.has ok y) ⟨i,N.num _ i,z⟩

theorem Eval.neg (a : N.Eval p Q) : N.Eval p.neg (fun σ => ¬Q σ) :=
  a.imp (atom (Q:=fun _ => False) N fun _ => .bot)

theorem Eval.both (a : N.Eval p Q) (b : N.Eval q T) :
    N.Eval (p.both q) (fun σ => Q σ ∧ T σ) :=
  (a.imp b.neg).neg.congr fun _ => by tauto

theorem Eval.ex (x : ℕ) (a : N.Eval p Q) :
    N.Eval (F.ex .num x p) (fun σ => ∃ i, Q (update σ x i)) :=
  (a.neg.all x).neg.congr fun _ => by simp

variable (N)
include N

theorem first (p : Formula) (t : p.firstOrder) :
    N.Eval (F.numbers p) (fun σ => p.forget.Real standard (fun _ => False) σ) := by
  induction p with
  | eq x y => exact atom N (fun v => .eq x y)
  | rel i x y => exact atom N (fun v => .test i x y)
  | neg _ ih => exact (ih t).neg
  | and _ _ ih jh => exact (ih t.1).both (jh t.2)
  | ex x _ ih => exact (ih t).ex x
  | mem | exSet => exact t.elim

theorem arithmetic {p : Formula} (t : numberTruth p) : D.supplies (F.numbers p) := by
  obtain ⟨n,u⟩ := N.first p t.1
  refine ⟨0,?_⟩
  intro w v c ok r
  by_contra f
  exact Claim.neg.mp (u w v (N.start c n) ok f false r) (t.2 _)

#print axioms arithmetic
#print axioms Eval.imp
#print axioms Eval.all
end Engine
end OmegaY.PTO.Gap.Comp


namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Engine
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Engine D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}

def budget (b : Bool) (n : ℕ) (w : W) := if b then D.pay n w else N.finite n w

structure Live (N : Engine D P) (b : Bool) (n : ℕ) (w : W) : Prop where
  cost : N.budget b n w
  loss : ¬ D.win w

structure Move (N : Engine D P) (b : Bool) (w u : W) (f : Ren R O)
    : Prop extends D.Push w u f where
  stable : b = true → f.real N.outside = N.outside
  keep : b = true → ∀ i, N.ticket w i → N.ticket u i

variable {N} {b : Bool} {u t : W} {f g : Ren R O}

def chain (f g : Ren R O) : Ren R O := ⟨g.real ∘ f.real,g.ord ∘ f.ord⟩

theorem Move.trans (a : N.Move b w u f) (c : N.Move b u t g) :
    N.Move b w t (chain f g) :=
  ⟨⟨fun h => c.ok (a.ok h),fun h z => c.has (a.ok h) (a.has h z)⟩,
    fun e => by simp [chain,a.stable e,c.stable e],
    fun e i z => c.keep e i (a.keep e i z)⟩

theorem Live.lower {i : ℕ} (l : N.Live b n w) (h : i ≤ n) : N.Live b i w := by
  refine ⟨?_,l.loss⟩
  cases b
  · exact N.small h l.cost
  exact N.lower h l.cost

theorem Live.start (l : N.Live true n w) (i : ℕ) : N.Live false i w :=
  ⟨N.start (N.lower (Nat.zero_le _) l.cost) i,l.loss⟩

theorem Live.budgeted (l : N.Live b (n+1) w) (ok : D.ok w v) (d : Bool) (p : F K r m)
    (a : Callable d p) (size : p.shape.depth ≤ N.cap)
    (j : ∀ u f, N.Move b w u f → N.Live b n u →
      D.demand u d (f.act v) p → D.win u) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u d (f.act v) p := by
  by_contra h
  apply l.loss
  cases b
  · apply N.allocate d p a size l.cost ok
    · intro u f z c t
      exact Classical.byContradiction fun m => m (j _ _
        ⟨z,by simp,by simp⟩ ⟨c,m⟩ t)
    intro u f z c t
    exact Classical.byContradiction fun m => h ⟨u,f,⟨z,by simp,by simp⟩,⟨c,m⟩,t⟩
  apply N.save d p a size l.cost ok
  · intro u f z q k c t
    exact Classical.byContradiction fun m => m (j _ _ ⟨z,fun _ => q,fun _ => k⟩ ⟨c,m⟩ t)
  intro u f z q k c t
  exact Classical.byContradiction fun m => h ⟨u,f,⟨z,fun _ => q,fun _ => k⟩,⟨c,m⟩,t⟩

theorem Live.opened (l : N.Live b (n+1) w) (ok : D.ok w v) (a : Callable true p)
    (r : D.has w false v p) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.demand u true (f.act v) p := by
  by_contra h
  obtain ⟨u,f,m,k,t⟩ := l.budgeted ok true p a (N.height r) (fun u f m k t => (h ⟨u,f,m,k,t⟩).elim)
  exact k.loss (N.invoke (m.ok ok) (m.has ok r) t)

theorem Live.inst (l : N.Live b (n+1) w) (ok : D.ok w v) {s : Kind} {i : ℕ}
    (r : D.has w true v (.all s i p)) {x : Arg R O s} (z : D.name w s x) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u true (f.act (put v s i x)) p := by
  by_contra h
  obtain ⟨u,f,m,k,t⟩ := l.budgeted (N.write ok z i) false p trivial (by
    have e := N.height r; change p.shape.depth + 1 ≤ _ at e; omega)
    (fun u f m k t => (h ⟨u,f,m,k,t⟩).elim)
  have a := N.read (m.ok (N.write ok z i)) s i
  exact k.loss (N.invoke (m.ok ok) (m.has ok r) ⟨_,a,by
    cases s <;> simp [get,Ren.act,put,comp_update] at t ⊢ <;> exact t⟩)

#print axioms Live.inst
#print axioms Live.opened
end Engine
end OmegaY.PTO.Gap.Comp


namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Engine
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Engine D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


theorem Live.arrow (l : N.Live b (n+2) w) (ok : D.ok w v)
    (r : D.has w true v (p.imp q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      (D.has u false (f.act v) p ∨ D.has u true (f.act v) q) := by
  have limit := N.height r
  change max p.shape.depth q.shape.depth + 1 ≤ _ at limit
  by_contra h
  obtain ⟨u,f,a,k,t⟩ := l.budgeted ok false p trivial (by omega) (by
    intro u f a k z
    obtain ⟨s,g,c,j,t⟩ := k.budgeted (a.ok ok) false q trivial (by omega) (by
      intro s g c j e
      exact (h ⟨s,chain f g,a.trans c,j,.inr e⟩).elim)
    exact (j.loss (N.invoke (c.ok (a.ok ok)) (c.has (a.ok ok) (a.has ok r))
      ⟨c.has (a.ok ok) (show D.has u true (f.act v) p from z),t⟩)).elim)
  exact h ⟨u,f,a,k.lower (Nat.le_succ _),.inl t⟩

theorem Live.notPos (l : N.Live b (n+2) w) (ok : D.ok w v)
    (r : D.has w true v p.neg) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u false (f.act v) p := by
  obtain ⟨u,f,a,j,e|e⟩ := l.arrow ok r
  · exact ⟨u,f,a,j,e⟩
  exact (j.loss (N.no .bot id (a.ok ok) e)).elim

theorem Live.notNeg (l : N.Live b (n+1) w) (ok : D.ok w v)
    (r : D.has w false v p.neg) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u true (f.act v) p := by
  obtain ⟨u,f,a,j,e⟩ := l.opened ok (by trivial) r
  change D.has u true (f.act v) p ∧ _ at e
  exact ⟨u,f,a,j,e.1⟩

theorem Live.dbl (l : N.Live b (n+3) w) (ok : D.ok w v)
    (r : D.has w d v p.neg.neg) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u d (f.act v) p := by
  cases d
  · obtain ⟨_,_,a,j,e⟩ := l.notNeg ok r
    obtain ⟨_,_,c,k,t⟩ := j.notPos (a.ok ok) e
    exact ⟨_,_,a.trans c,k,t⟩
  obtain ⟨_,_,a,j,e⟩ := l.notPos ok r
  obtain ⟨_,_,c,k,t⟩ := j.notNeg (a.ok ok) e
  exact ⟨_,_,a.trans c,k,t⟩

theorem Live.negArrow (l : N.Live b (n+1) w) (ok : D.ok w v)
    (r : D.has w false v (p.imp q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      D.has u true (f.act v) p ∧ D.has u false (f.act v) q := by
  obtain ⟨u,f,a,j,e⟩ := l.opened ok (by trivial) r
  exact ⟨u,f,a,j,e⟩

theorem Live.negAll (l : N.Live b (n+1) w) (ok : D.ok w v)
    (r : D.has w false v (.all s i p)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      ∃ x, D.name u s x ∧ D.has u false (put (f.act v) s i x) p := by
  obtain ⟨u,f,a,j,e⟩ := l.opened ok (by trivial) r
  exact ⟨u,f,a,j,e⟩

def arr (p q : F K r m) := (p.both q.neg).neg
def univ (s : Kind) (i : ℕ) (p : F K r m) := (F.ex s i p.neg).neg

theorem Live.arrYes (l : N.Live b (n+8) w) (ok : D.ok w v)
    (r : D.has w true v (arr p q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      (D.has u false (f.act v) p ∨ D.has u true (f.act v) q) := by
  obtain ⟨_,_,a,j,e⟩ := l.dbl (p := p.imp q.neg.neg) ok r
  obtain ⟨_,_,c,k,e|e⟩ := j.arrow (a.ok ok) e
  · exact ⟨_,_,a.trans c,k.lower (Nat.le_add_right _ _),.inl e⟩
  obtain ⟨_,_,t,l,z⟩ := k.dbl (c.ok (a.ok ok)) e
  exact ⟨_,_,(a.trans c).trans t,l,.inr z⟩

theorem Live.arrNo (l : N.Live b (n+7) w) (ok : D.ok w v)
    (r : D.has w false v (arr p q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      D.has u true (f.act v) p ∧ D.has u false (f.act v) q := by
  obtain ⟨_,_,a,j,e⟩ := l.dbl (p := p.imp q.neg.neg) ok r
  obtain ⟨_,_,c,k,y,e⟩ := j.negArrow (a.ok ok) e
  obtain ⟨_,_,t,l,z⟩ := k.dbl (c.ok (a.ok ok)) e
  exact ⟨_,_,(a.trans c).trans t,l,t.has (c.ok (a.ok ok)) y,z⟩
end Engine
end OmegaY.PTO.Gap.Comp


namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Engine
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Engine D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}

def rename (f : Ren R O) : (s : Kind) → Arg R O s → Arg R O s
  | .num => id
  | .set => f.real
  | .ord => f.ord

theorem moved (f : Ren R O) (v : Vals R O) (s : Kind) (i : ℕ) (x : Arg R O s) :
    f.act (put v s i x) = put (f.act v) s i (rename f s x) := by
  cases s <;> simp [Ren.act,put,rename,comp_update]

theorem Move.name {u : W} {f : Ren R O} (a : N.Move b w u f)
    (ok : D.ok w v) {z : Arg R O s} (z' : D.name w s z) :
    D.name u s (rename f s z) := by
  have h := N.read (a.ok (N.write ok z' 0)) s 0
  rwa [moved,get_put] at h

theorem Live.univYes (l : N.Live b (n+7) w) (ok : D.ok w v)
    (r : D.has w true v (univ s i p)) {x : Arg R O s} (z : D.name w s x) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u true (f.act (put v s i x)) p := by
  obtain ⟨_,f,a,j,e⟩ := l.dbl (p := .all s i p.neg.neg) ok r
  obtain ⟨_,g,c,k,y⟩ := j.inst (a.ok ok) e (a.name ok z)
  rw [← moved] at y
  obtain ⟨_,_,t,h,d⟩ := k.dbl (c.ok (a.ok (N.write ok z i))) y
  exact ⟨_,_,(a.trans c).trans t,h,d⟩

theorem Live.univNo (l : N.Live b (n+7) w) (ok : D.ok w v)
    (r : D.has w false v (univ s i p)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      ∃ x, D.name u s x ∧ D.has u false (put (f.act v) s i x) p := by
  obtain ⟨_,_,a,j,e⟩ := l.dbl (p := .all s i p.neg.neg) ok r
  obtain ⟨_,_,c,k,x,z,y⟩ := j.negAll (a.ok ok) e
  have h := c.ok (a.ok ok)
  obtain ⟨_,_,t,l,d⟩ := k.dbl (N.write h z i) y
  rw [moved] at d
  exact ⟨_,_,(a.trans c).trans t,l,_,t.name h z,d⟩

def mem (i : ℕ) : F K r m := .atom (.mem i 0)
def premise (t : ℕ) : F K r m := univ .num 1 (arr (.atom (.test t 1 0)) (mem 1))
def progress (t : ℕ) : F K r m := univ .num 0 (arr (premise t) (mem 0))
def total : F K r m := univ .num 0 (mem 0)
def induction (t : ℕ) : F K r m := univ .set 0 (arr (progress t) total)
theorem sameInd (t : ℕ) : (induction t : F K r m) = F.numbers (inductionOn t) := by rfl

end Engine
end OmegaY.PTO.Gap.Comp


namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Engine
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Engine D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


theorem Live.indStep (x : ℕ) {w : W} {v : Vals R O}
    (l : N.Live false (30*(x+1)) w) (ok : D.ok w v)
    (p : D.has w true v (progress lessIndex))
    (h : D.has w false (put v .num 0 x) (mem 0)) : False := by
  induction x using Nat.strong_induction_on generalizing w v with
  | h x ih =>
    let vx := put v .num 0 x
    have ox : D.ok w vx := N.write ok (N.num _ x) 0
    have l' : N.Live false (30*x+30) w := by rw [Nat.mul_add, Nat.mul_one] at l; exact l
    obtain ⟨_,_,a,j,e⟩ := l'.univYes (p := arr (premise lessIndex) (mem 0))
      ok p (N.num _ x)
    obtain ⟨_,_,c,k,z|z⟩ := j.arrYes (a.ok ox) e
    · have ac := a.trans c
      obtain ⟨_,_,t,g,y,hy,b⟩ :=
        k.univNo (p := arr (.atom (.test lessIndex 1 0)) (mem 1)) (ac.ok ox) z
      have oy := N.write (t.ok (ac.ok ox)) hy 1
      obtain ⟨u,f,d,r,lt,no⟩ := g.arrNo oy b
      have yx : y < x := by
        by_contra bad
        apply r.loss
        refine N.no (.test lessIndex 1 0) ?_ (d.ok oy) lt
        simpa [standard_less,Ren.act,put,vx] using bad
      have move := (ac.trans t).trans d
      refine ih y yx (r.lower (Nat.le_trans (Nat.mul_le_mul_left 30 (show y+1 ≤ x from yx)) (Nat.le_succ _))) (move.ok ok) (move.has ok p) ?_
      apply N.member (i := 1) (j := 0) _ _ no
      · simp [Ren.act,put]
      · rfl
    exact k.loss (N.invoke (c.ok (a.ok ox)) ((a.trans c).has ox h) z)

include N in
theorem natInd : D.supplies (F.numbers (inductionOn lessIndex)) := by
  rw [← sameInd]
  refine ⟨21,?_⟩
  intro w v pay ok h
  by_contra loss
  have l : N.Live true (0+7+7+7) w := ⟨pay,loss⟩
  obtain ⟨_,_,a,j,x,hx,e⟩ := l.univNo (p := arr (progress lessIndex) total) ok h
  have ox := N.write (a.ok ok) hx 0
  obtain ⟨_,_,c,k,p,z⟩ := j.arrNo ox e
  obtain ⟨_,_,t,g,y,_,no⟩ := k.univNo (p := mem 0) (c.ok ox) z
  exact (g.start _).indStep y (t.ok (c.ok ox)) (t.has (c.ok ox) p) no

#print axioms natInd
end Engine
end OmegaY.PTO.Gap.Comp
