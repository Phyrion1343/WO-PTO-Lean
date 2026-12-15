import OneYTruth.BareGap.Budget

/-! Fresh ordinal blocks, each containing the complete finite slot list. Stored and current reserves are separated. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

variable {B : Base r N m} {w u v : B.State L} {c a x y : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
open World

variable {n : ℕ}

theorem upper_four {s : Finset (Dot (r+1) m)}
    {a : Fin (L+6) → Dot (r+1) m} (h : BatchAt s N x j a)
    (pos : 0 < r) : Bar 0 2 (a ⟨4,by omega⟩) x :=
  depth_of_four
    ((h.between ⟨1,by omega⟩ ⟨2,by omega⟩ (show 1 < (2:ℕ) by decide)).lower pos)
    ((h.between _ ⟨3,by omega⟩ (show 2 < (3:ℕ) by decide)).lower pos)
    ((h.between _ ⟨4,by omega⟩ (show 3 < (4:ℕ) by decide)).lower pos)
    ((h.toCut _).lower pos)

theorem extendTop (ctrl : Bar r i w.b y) (l : j < i) (k : j < N) :
    ∃ u : B.State L, ∃ e, ∃ b : Fin (L+1) → Dot (r+1) m,
      Extended B.W w u e b ∧ Bar r j e w.b ∧ Captures w.points N w.b e ∧
        (0 < r → Bar 0 2 (b 0) w.b) ∧ ∀ z, Bar r j (b z) w.b ∧ Captures w.points N w.b (b z) := by
  obtain ⟨a,h⟩ := batch l ctrl w.below N k (L+6)
  let b (i : Fin (L+1)) : Fin (L+6) := ⟨i.val+4,by omega⟩
  obtain ⟨u,t⟩ := World.extend B.W w (a 0) (fun i => a (b i))
    (fun _ m => h.after _ m _) (h.mono (show (0:ℕ) < 0+4 by decide))
    (fun p q l => h.mono (show p.val+4 < q.val+4 from Nat.add_lt_add_right l _))
    (fun _ => (h.toCut _).lt)
  exact ⟨u,_,_,t,h.toCut _,h.capture _,upper_four h,fun z => ⟨h.toCut _,h.capture _⟩⟩

theorem refill (control : (Grade.top (i+1)).Paid N w.b y) (n : ℕ) :
    ∃ u, Rebase B.W w u id ∧ u.b = w.b ∧ Chain u i n u.b := by
  induction n with
  | zero =>
    obtain ⟨u,b,e,_⟩ := World.anchors B.W w ∅ (by simp)
    exact ⟨u,b,e,by trivial⟩
  | succ n ih =>
    obtain ⟨u,b,e,p⟩ := ih
    rw [← e] at control
    have l := Nat.lt_succ_self i
    have k := l.trans control.1
    obtain ⟨z,x,_,t,h,g,_⟩ := extendTop (w:=u) control.2 l k
    have d : Rebase B.W w z id := ⟨b.toEmbed.follow t.toEmbed,b.eq.trans t.eq,
      (t.same.trans e).le⟩
    exact ⟨z,d,t.same.trans e,x,t.reserve,⟨k,by rw [t.same]; exact h⟩,p.saved t.toEmbed g⟩

structure Spawn (w u : B.State L) (f : Dot (r+1) m → Dot (r+1) m)
    (i n : ℕ) (x : Dot (r+1) m) : Prop extends Flow w u f (.top i) where
  eq : w.tickets = u.tickets
  lt : u.b < w.b
  new : x ∈ u.ord
  after : ∀ a ∈ w.points, f a < x
  edge : (Grade.top (i-1)).Paid N x u.b
  tall : 0 < r → Bar 0 2 x u.b
  active : ∀ l, Armed u l x u.b
  pay : Budget u i n
  stored : ∀ z g, View u x z g → Flow w z (g ∘ f) (.top i) ∧ Budget z i n

theorem install (pos : 0 < i) (step : Flow w u f (.top i)) (eq : w.tickets = u.tickets)
    (ctr : (Grade.top i).Paid N u.b w.b) (rest : Chain u i (n+1) u.b) :
    ∃ z x, Spawn w z f i n x := by
  have l : i-1 < i := by omega
  have k := l.trans ctr.1
  obtain ⟨s,e,a,b,_,_,tall,cap⟩ := extendTop (w:=u) ctr.2 l k
  have prior (x) (m : x ∈ w.points) : f x < a 0 := (b.later _ (step.point m)).trans b.prior
  have saved : Chain s i (n+1) (a 0) := rest.saved b.toEmbed (cap 0).2
  have h := step.extend b.toEmbed b.same
  refine ⟨s,a 0,h,eq.trans b.eq,b.same.trans_lt ctr.lt,b.new,prior,⟨k,?_⟩,by rw [b.same]; exact tall,?_,
    .inl (rest.change b.toEmbed b.same),?_⟩
  · rw [b.same]; exact (cap 0).1
  · intro r j
    rw [b.positions,b.same]
    exact (cap j).1.lower r.isLt
  intro z g d
  have old (x) (m : x ∈ w.points) : f x ∈ s.low (a 0) := mem_low.mpr ⟨h.point m,prior _ m⟩
  have t := (cap 0).2
  refine ⟨⟨h.toRich.chain d.toRich prior,?_,?_,?_⟩,.inl (saved.future d)⟩
  · intro r x m _ v
    exact d.full _ _ (old _ m) _ (old _ m)
      (t.line _ _ (step.point m) _ (step.point m) (step.arms r x m trivial v))
  · intro r x m _ v
    exact step.backEnd r _ m trivial (t.back _ _ (step.point m) (d.ret _ _ (old _ m) v))
  intro q l key x m v
  rw [← Grade.compose]
  exact (t.paid B.room (step.support key) (step.point m) (step.ends _ l key x m v)).restore
    d (key.map old) (old _ m)

theorem spawn (rpos : 0 < r) (pos : 0 < i) (e : Budget w i (n+1)) :
    ∃ u f x, Spawn w u f i n x := by
  rcases e with ⟨a,s,c,t⟩|⟨a,s,c⟩
  · obtain ⟨u,f,b,r,h,d,_⟩ := cut rpos s c
    obtain ⟨z,x,h⟩ := install pos b r (by rw [h]; exact c) (t.future d)
    exact ⟨z,f,x,h⟩
  obtain ⟨u,f,b,eq,h,d,_⟩ := cut rpos s c
  have ctr : (Grade.top (i+1)).Paid N u.b w.b := by rw [h]; exact c
  obtain ⟨v,t,g,p⟩ := refill ctr (n+1)
  obtain ⟨z,x,h⟩ := install pos ((b.castTop (Nat.le_succ i)).extend t.toEmbed g)
    (eq.trans t.eq) (by rw [g]; exact ⟨Nat.lt_trans (Nat.lt_succ_self i) ctr.1,ctr.2.less (Nat.le_succ i)⟩) p
  exact ⟨z,f,x,h⟩

end OmegaY.PTO.Gap.Comp.Plane
