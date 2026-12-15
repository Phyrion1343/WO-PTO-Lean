import OneYTruth.Gap.CompNumeric

/-! A depth bound chosen from the derivation before the reflection
table is selected. Number induction can still require arbitrarily
many operations, so depth and remaining operations are independent. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO.ACA
variable {K r m : ℕ} {R O W : Type}

structure Meter (D : Data K r m R O W) where
  cap : ℕ
  height : ∀ {w v d p}, D.has w d v p → p.shape.depth ≤ cap
  lower : ∀ {i j w}, i ≤ j → D.pay j w → D.pay i w
  sub : ∀ {w v}, D.ok w v → ∀ σ, D.ok w (v.subst σ)
  read : ∀ {w v}, D.ok w v → ∀ s i, D.name w s (get v s i)
  write : ∀ {w v s a}, D.ok w v → D.name w s a → ∀ i, D.ok w (put v s i a)
  atoms : ∀ {w}, D.pay 0 w → ¬D.win w → ∃ B : Frame K r m ℕ R O,
    ∀ d v a, D.ok w v → D.has w d v (.atom a) → Claim.Signed d (B.atom v a)
  invoke : ∀ {w v d p}, D.ok w v → D.has w d v p → D.demand w d v p → D.win w
  alloc : ∀ {w v n} (d) (p : F K r m), Callable d p → p.shape.depth ≤ cap → D.pay (n+1) w → D.ok w v →
    (∀ u f, D.Push w u f → D.pay n u → D.demand u d (f.act v) p → D.win u) →
    (∀ u f, D.Push w u f → D.pay n u → D.has u d (f.act v) p → D.win u) →
    D.win w

theorem Data.EnvOK.advance {D : Data K r m R O W} {Γ : Context K r m}
    {w u : W} {v : Vals R O} {f : Ren R O}
    (a : D.EnvOK w v Γ) (h : Meter D) (ok : D.ok w v)
    (m : D.Push w u f) : D.EnvOK u (f.act v) Γ :=
  fun c l => m.has (h.sub ok _) (a c l)

namespace Meter
theorem tableau {T : Theory K r m} {Γ : Context K r m} (d : Refute T Γ) :
    ∃ k : ℕ, ∀ {R O W : Type} {D : Data K r m R O W} (h : Meter D), k ≤ h.cap →
      (∀ p ∈ T, p.shape.depth ≤ h.cap → D.supplies p) → D.contradiction Γ := by
  induction d with
  | @close Γ no =>
    refine ⟨0,?_⟩
    intro R O W D h _ _
    refine ⟨0,?_⟩
    intro w v energy ok inputs
    by_contra l
    obtain ⟨B,hB⟩ := h.atoms energy l
    apply no
    refine ⟨pull B v,Val.ident,?_⟩
    intro d σ a e
    rw [Val.id_subst,pull_atom B v a]
    exact hB _ _ _ (h.sub ok _) (inputs _ e)
  | @cut Γ σ p _ _ left right =>
    obtain ⟨k,a⟩ := left
    obtain ⟨j,b⟩ := right
    refine ⟨max (max k j) p.shape.depth,?_⟩
    intro R O W D h lim supply
    have hP : p.shape.depth ≤ h.cap := by omega
    obtain ⟨n,l⟩ := a h (by omega) supply
    obtain ⟨m,r⟩ := b h (by omega) supply
    refine ⟨max n m+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc false p trivial hP energy (h.sub ok (Env.read σ))
    · exact fun _ _ a cost val => l _ _ (h.lower (le_max_left _ _) cost) (a.ok ok)
        ((inputs.advance h ok a).add val)
    · exact fun _ _ a cost val => r _ _ (h.lower (le_max_right _ _) cost) (a.ok ok)
        ((inputs.advance h ok a).add val)
  | @use Γ p σ ax _ rest =>
    obtain ⟨k,a⟩ := rest
    refine ⟨max k p.shape.depth,?_⟩
    intro R O W D h lim supply
    have hP : p.shape.depth ≤ h.cap := by omega
    obtain ⟨n,l⟩ := a h (by omega) supply
    obtain ⟨m,r⟩ := supply p ax hP
    refine ⟨max n m+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc false p trivial hP energy (h.sub ok (Env.read σ))
    · exact fun _ _ a cost val => l _ _ (h.lower (le_max_left _ _) cost) (a.ok ok)
        ((inputs.advance h ok a).add val)
    · exact fun _ _ a cost val => r _ _ (h.lower (le_max_right _ _) cost)
        (a.ok (h.sub ok _)) val
  | @arrow Γ σ p q e _ _ left right =>
    obtain ⟨k,a⟩ := left
    obtain ⟨j,b⟩ := right
    refine ⟨max (max k j) (max p.shape.depth q.shape.depth),?_⟩
    intro R O W D h lim supply
    have hP : p.shape.depth ≤ h.cap := by omega
    have hQ : q.shape.depth ≤ h.cap := by omega
    obtain ⟨n,l⟩ := a h (by omega) supply
    obtain ⟨m,r⟩ := b h (by omega) supply
    refine ⟨max n m+2,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc false p trivial hP energy (h.sub ok (Env.read σ))
    · intro u f a cost val
      have ok' := a.ok (h.sub ok (Env.read σ))
      apply h.alloc false q trivial hQ cost ok'
      · exact fun _ _ b next vq => r _ _ (h.lower (le_max_right _ _) next) (b.ok (a.ok ok))
          (((inputs.advance h ok a).advance h (a.ok ok) b).add vq)
      · intro _ _ b _ k
        exact h.invoke (b.ok ok') (b.has ok' (a.has (h.sub ok _) (inputs _ e)))
          ⟨b.has ok' val,k⟩
    · exact fun _ _ a cost val => l _ _ (h.lower (le_max_left _ _ |>.trans (Nat.le_succ _)) cost)
        (a.ok ok) ((inputs.advance h ok a).add val)
  | @deny Γ σ p q e _ rest =>
    obtain ⟨k,a⟩ := rest
    refine ⟨max k (F.imp p q).shape.depth,?_⟩
    intro R O W D h lim supply
    have hP : (F.imp p q).shape.depth ≤ h.cap := by omega
    obtain ⟨n,l⟩ := a h (by omega) supply
    refine ⟨n+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc true (.imp p q) trivial hP energy (h.sub ok (Env.read σ))
    · intro u f a cost val
      exact l _ _ cost (a.ok ok) (((inputs.advance h ok a).add val.2).add val.1)
    · exact fun _ _ a _ val => h.invoke (a.ok (h.sub ok _))
        (a.has (h.sub ok _) (inputs _ e)) val
  | @inst Γ σ s x p y e _ rest =>
    obtain ⟨k,a⟩ := rest
    refine ⟨max k p.shape.depth,?_⟩
    intro R O W D h lim supply
    have hP : p.shape.depth ≤ h.cap := by omega
    obtain ⟨n,l⟩ := a h (by omega) supply
    refine ⟨n+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc false p trivial hP energy (h.sub ok (Env.read (Env.put σ s x y)))
    · exact fun _ _ a cost val => l _ _ cost (a.ok ok) ((inputs.advance h ok a).add val)
    · intro u f a _ val
      have av := a.ok ok
      rw [Ren.subst,sub_put] at val
      exact h.invoke (a.ok (h.sub ok _)) (a.has (h.sub ok _) (inputs _ e))
        ⟨_,h.read av s y,val⟩
  | @witness Γ σ s x p y e fresh _ rest =>
    obtain ⟨k,a⟩ := rest
    refine ⟨max k (F.all s x p).shape.depth,?_⟩
    intro R O W D h lim supply
    have hP : (F.all s x p).shape.depth ≤ h.cap := by omega
    obtain ⟨n,l⟩ := a h (by omega) supply
    refine ⟨n+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc true (.all s x p) trivial hP energy (h.sub ok (Env.read σ))
    · rintro u f a cost ⟨z,name,val⟩
      apply l _ _ cost (h.write (a.ok ok) name y)
      apply ((inputs.advance h ok a).freeze fresh z).add
      rw [sub_put,Comp.freeze (fresh _ e),get_put]
      exact val
    · exact fun _ _ a _ val => h.invoke (a.ok (h.sub ok _))
        (a.has (h.sub ok _) (inputs _ e)) val

end Meter
structure Engine (D : Data K r m R O W) (P : ℕ → ℕ → Prop) extends Meter D where
  room : 50 ≤ cap
  /-- All finite budgets below the ordinary prices are available only
  at an ordinary payment or a branch that chose a finite budget. -/
  finite : ℕ → W → Prop
  start : ∀ {w}, D.pay 0 w → ∀ n, finite n w
  small : ∀ {w i j}, i ≤ j → finite j w → finite i w
  allocate : ∀ {w v n} (d) (p : F K r m), Callable d p → p.shape.depth ≤ cap → finite (n+1) w → D.ok w v →
    (∀ u f, D.Push w u f → finite n u → D.demand u d (f.act v) p → D.win u) →
    (∀ u f, D.Push w u f → finite n u → D.has u d (f.act v) p → D.win u) →
    D.win w
  num : ∀ w i, D.name w .num i
  member : ∀ {w d} {v v' : Vals R O} {i j a b}, v.num i = v'.num a → v.real j = v'.real b →
    D.has w d v (.atom (.mem i j)) → D.has w d v' (.atom (.mem a b))
  yes : ∀ {w v a p}, NumAtom v a p → p → D.ok w v → finite 1 w →
    D.has w false v (.atom a) → D.win w
  no : ∀ {w v a p}, NumAtom v a p → ¬p → D.ok w v →
    D.has w true v (.atom a) → D.win w
  outside : R
  ext : ∀ w, D.name w .set outside
  /-- Only allocations actually used by the compiler must preserve
  the external label. -/
  fixed : ∀ {w v n} (d) (p : F K r m), Callable d p → p.shape.depth ≤ cap → D.pay (n+1) w → D.ok w v →
    (∀ u f, D.Push w u f → f.real outside = outside → D.pay n u →
      D.demand u d (f.act v) p → D.win u) →
    (∀ u f, D.Push w u f → f.real outside = outside → D.pay n u →
      D.has u d (f.act v) p → D.win u) →
    D.win w
  ticket : W → ℕ → Prop
  /-- Preservation on both sides of an installation. -/
  save : ∀ {w v n} (d) (p : F K r m), Callable d p → p.shape.depth ≤ cap → D.pay (n+1) w → D.ok w v →
    (∀ u f, D.Push w u f → f.real outside = outside → (∀ z, ticket w z → ticket u z) →
      D.pay n u → D.demand u d (f.act v) p → D.win u) →
    (∀ u f, D.Push w u f → f.real outside = outside → (∀ z, ticket w z → ticket u z) →
      D.pay n u → D.has u d (f.act v) p → D.win u) →
    D.win w
  readTicket : ∀ {w v i j}, D.ok w v → v.real j = outside →
    D.has w true v (.atom (.mem i j)) → ticket w (v.num i)
  issue : ∀ {w v i j}, D.ok w v → v.real j = outside →
    ticket w (v.num i) → D.pay 0 w → D.has w false v (.atom (.mem i j)) → D.win w
  ask : ∀ {w n x}, ticket w x → D.pay (n+1) w →
    (∀ y, P y x → ∀ u f, D.Push w u f → f.real outside = outside →
      D.pay n u → ticket u y → D.win u) → D.win w

#print axioms Meter.tableau
end OmegaY.PTO.Gap.Comp
