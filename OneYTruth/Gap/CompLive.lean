import OneYTruth.Gap.CompArith

/-! Read signed formulas at a nonwinning state. Each logical
destructor costs one installation, and preserves all inputs through
the recorded renaming. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Numeric
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Numeric D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}

def budget (b : Bool) (n : ℕ) (w : W) := if b then D.pay n w else N.finite n w

structure Live (N : Numeric D P) (b : Bool) (n : ℕ) (w : W) : Prop where
  cost : N.budget b n w
  loss : ¬ D.win w

structure Move (N : Numeric D P) (b : Bool) (w u : W) (f : Ren R O)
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
    (a : Callable d p) (j : ∀ u f, N.Move b w u f → N.Live b n u →
      D.demand u d (f.act v) p → D.win u) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u d (f.act v) p := by
  by_contra h
  apply l.loss
  cases b
  · apply N.allocate d p a l.cost ok
    · intro u f z c t
      exact Classical.byContradiction fun m => m (j _ _
        ⟨z,by simp,by simp⟩ ⟨c,m⟩ t)
    intro u f z c t
    exact Classical.byContradiction fun m => h ⟨u,f,⟨z,by simp,by simp⟩,⟨c,m⟩,t⟩
  apply N.save d p a l.cost ok
  · intro u f z q k c t
    exact Classical.byContradiction fun m => m (j _ _ ⟨z,fun _ => q,fun _ => k⟩ ⟨c,m⟩ t)
  intro u f z q k c t
  exact Classical.byContradiction fun m => h ⟨u,f,⟨z,fun _ => q,fun _ => k⟩,⟨c,m⟩,t⟩

theorem Live.opened (l : N.Live b (n+1) w) (ok : D.ok w v) (a : Callable true p)
    (r : D.has w false v p) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.demand u true (f.act v) p := by
  by_contra h
  obtain ⟨u,f,m,k,t⟩ := l.budgeted ok true p a (fun u f m k t => (h ⟨u,f,m,k,t⟩).elim)
  exact k.loss (N.invoke (m.ok ok) (m.has ok r) t)

theorem Live.inst (l : N.Live b (n+1) w) (ok : D.ok w v) {s : Kind} {i : ℕ}
    (r : D.has w true v (.all s i p)) {x : Arg R O s} (z : D.name w s x) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u true (f.act (put v s i x)) p := by
  by_contra h
  obtain ⟨u,f,m,k,t⟩ := l.budgeted (N.write ok z i) false p trivial
    (fun u f m k t => (h ⟨u,f,m,k,t⟩).elim)
  have a := N.read (m.ok (N.write ok z i)) s i
  exact k.loss (N.invoke (m.ok ok) (m.has ok r) ⟨_,a,by
    cases s <;> simp [get,Ren.act,put,comp_update] at t ⊢ <;> exact t⟩)

#print axioms Live.inst
#print axioms Live.opened
end Numeric
end OmegaY.PTO.Gap.Comp
