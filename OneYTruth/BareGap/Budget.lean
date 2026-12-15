import OneYTruth.BareGap.Armed

/-! Top reserves of a prescribed finite length. Every link is a genuine edge of the final band. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

variable {B : Base r N m} {w u v : B.State L} {c a x y : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
open World

variable {n k : ℕ}
def Chain (w : B.State L) (i : ℕ) : ℕ → Dot (r+1) m → Prop
  | 0,_ => True
  | n+1,b => ∃ x, w.Site x ∧ (Grade.top i).Paid N x b ∧ Chain w i n x

theorem Chain.lower (e : Chain w i n x) (l : k ≤ n) : Chain w i k x := by
  induction k generalizing n x with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,b,e,h⟩ := e
      exact ⟨a,b,e,ih h (by omega)⟩

theorem Chain.map (e : Chain w i n x) (b : Rich w c u f)
    (xc : x < c) (s : x ∈ w.points) : Chain u i n (f x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,b',e,h⟩ := e
    have lt := e.lt.trans xc
    have a' := b.num r i e.1 a (World.mem_low.mpr ⟨b'.mem,lt⟩)
      x (World.mem_low.mpr ⟨s,xc⟩) e.2
    exact ⟨_,b.sites a b' lt,⟨e.1,a'⟩,ih h lt b'.mem⟩

theorem Chain.future (e : Chain w i n x) (b : View w x u f) :
    Chain u i n u.b := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨a,s,e,rest⟩ := e
    have m := b.bar r i e.1 a (World.mem_low.mpr ⟨s.mem,e.lt⟩) e.2
    exact ⟨_,b.sites _ s e.lt,⟨e.1,m⟩,rest.map b.toRich e.lt s.mem⟩

def Budget (w : B.State L) (i n : ℕ) :=
  Chain w i (n+1) w.b ∨ ∃ s, w.Site s ∧ (Grade.top (i+1)).Paid N s w.b

theorem Budget.lower (e : Budget w i n) (l : k ≤ n) : Budget w i k :=
  e.imp_left (fun h => h.lower (by omega))

theorem Budget.start (e : Budget w (i+1) 0) (n : ℕ) : Budget w i n := by
  right
  rcases e with ⟨x,s,e,_⟩|⟨x,s,e⟩
  · exact ⟨x,s,e⟩
  exact ⟨x,s,⟨Nat.lt_trans (Nat.lt_succ_self _) e.1,e.2.less (Nat.le_succ _)⟩⟩


theorem Chain.saved (a : Chain w i n w.b) (h : Embed B.W w w.b u id)
    (cap : Captures w.points N w.b x) : Chain u i n x := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨z,s,e,k⟩ := a
    exact ⟨z,h.sites z s e.lt,cap.paid B.room trivial s.mem e,
      k.map (Rich.of_id h) e.lt s.mem⟩

theorem Captures.refl (s : Finset (Dot (r+1) m)) (N) (x) : Captures s N x x :=
  ⟨fun _ _ _ _ _ h => h,fun _ _ _ _ _ h => h,fun _ _ _ h => h⟩

theorem Chain.change (a : Chain w i n w.b)
    (h : Embed B.W w w.b u id) (eq : u.b = w.b) : Chain u i n u.b :=
  a.saved h (by rw [eq]; exact Captures.refl _ _ _)

theorem Budget.change (a : Budget w i n)
    (h : Embed B.W w w.b u id) (eq : u.b = w.b) : Budget u i n := by
  rcases a with a|⟨x,s,e⟩
  · exact .inl (a.change h eq)
  exact .inr ⟨x,h.sites _ s e.lt,by rw [eq]; exact e⟩

end OmegaY.PTO.Gap.Comp.Plane
