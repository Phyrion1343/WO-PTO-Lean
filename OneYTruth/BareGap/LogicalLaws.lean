import OneYTruth.BareGap.Drive

/-! Supply the order and equality axioms and allocate a fresh armed name. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {md : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}
open Engine

theorem routeOrder (a : T.Route w u f) (ok : Ready w w.b v) (i j) :
    ((Store.map f v).ord i < (Store.map f v).ord j ↔ v.ord i < v.ord j) ∧
    ((Store.map f v).ord i = (Store.map f v).ord j ↔ v.ord i = v.ord j) :=
  ⟨(a.cmp _ _ (ok .ord i) (ok .ord j)).1,(a.cmp _ _ (ok .ord i) (ok .ord j)).2.1⟩


variable [WellFoundedLT (Dot (r+1) m)]
theorem later (pay : T.data.pay (n+1) w)
    (step : ∀ u f, T.Route w u f → T.data.pay n u → ∀ z, z ∈ u.ord →
      (∀ a ∈ w.ord, f a < z) → (∀ l, Armed u l z u.b) → T.Win u) : T.Win w := by
  obtain ⟨u,f,x,a⟩ := spawn T.pos (Nat.succ_pos (cap D)) pay
  exact raised a (step _ _ a.toFlow a.pay _ a.new (fun z m => a.after _ (World.ordinal m).mem) a.active)

variable (M : Engine T.data T.P)
include M

theorem simple (q : BasicLaw p) : T.data.supplies p := by
  refine ⟨expense p,?_⟩
  intro w v pay ok h
  by_contra loss
  have l : M.Live true (0+expense p) w := ⟨by rw [Nat.zero_add]; exact pay,loss⟩
  obtain ⟨u,f,a,j,y⟩ := l.trace ok q.1 h
  obtain ⟨B,en,eo,el,_,b⟩ := compatible (T:=T) (w:=u) j.cost j.loss
  exact Claim.neg.mp (trace_real B (fun x d => b d _ x (a.ok ok)) y) (q.2 B en eo el _)

theorem posNot {i j : ℕ} (pay : T.data.pay 2 w)
    (ok : T.data.ok w v) (lt : v.ord i < v.ord j)
    (h : T.data.has w true v (F.atom (.below i j)).neg) : T.Win w := by
  apply allocate false (.atom (.below i j)) trivial (Nat.zero_le _) pay (Nat.le_succ _) ok
  · intro u f a pay z
    have ha := (routePush a).ok ok
    have hx := (routePush a).has ok h
    apply allocate false F.bot trivial (Nat.zero_le _) pay (Nat.le_succ _) ha
    · intro t g b pay q
      by_contra loss
      obtain ⟨_,_,_,_,_,p⟩ := compatible (T:=T) (w:=t) pay loss
      exact Claim.pos.mp (p _ _ .bot ((routePush b).ok ha) q)
    intro t g b pay q
    have z' : T.data.has u true (Store.map f v) (.atom (.below i j)) := z
    exact M.invoke ((routePush b).ok ha) ((routePush b).has ha hx)
      ⟨(routePush b).has ha z',q⟩
  intro u f a pay z
  by_contra loss
  obtain ⟨B,_,_,el,_,p⟩ := compatible (T:=T) (w:=u) (M.lower (by decide) pay) loss
  apply Claim.neg.mp (p _ _ _ ((routePush a).ok ok) z)
  rw [Frame.atom,el]
  exact (routeOrder a ok i j).1.mpr lt

theorem larger (i j : ℕ) (ne : i ≠ j) :
    T.data.supplies (F.ex .ord j (.atom (.below i j))) := by
  refine ⟨5,?_⟩
  intro w v pay ok h
  by_contra loss
  have l : M.Live true 5 w := ⟨pay,loss⟩
  obtain ⟨s,ρ,a,k,y⟩ := l.notNeg ok h
  apply k.loss
  apply later (n := 3) k.cost
  intro u f b pay z hz lt _
  have o := (routePush b).ok (a.ok ok)
  have name : T.data.name u .ord z := ⟨hz,u.below _ (World.ordinal hz).mem⟩
  have ov := M.write o name j
  have lt' : (put (Store.map f (ρ.act v)) .ord j z).ord i < (put (Store.map f (ρ.act v)) .ord j z).ord j := by
    simp [put,ne,Store.map,ren,Ren.act]
    exact lt _ ((show Ready s s.b _ from a.ok ok) .ord i).1
  apply allocate false (F.atom (.below i j)).neg trivial (le_trans (by exact Nat.le_of_ble_eq_true rfl) T.space) pay (Nat.le_succ _) ov
  · intro t g c pay r
    exact posNot M pay ((routePush c).ok ov) ((routeOrder c ov i j).1.mpr lt') r
  intro t g c pay r
  have ht := (routePush c).ok ov
  have nm := M.read ht .ord j
  rw [Store.write] at r
  exact M.invoke ((routePush c).ok o) ((routePush c).has o ((routePush b).has (a.ok ok) y))
    ⟨g z,by simpa [Store.map,get,Ren.act,put,ren] using nm,r⟩

theorem laws (h : Law p) : T.data.supplies p := by
  rcases base_split h with q|⟨i,j,ne,rfl⟩
  · exact simple M q
  exact larger M i j ne


end Kit

end OmegaY.PTO.Gap.Comp.Plane
