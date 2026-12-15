import OneYTruth.BareGap.Outcome
import OneYTruth.Gap.CompOverlay

/-! Static grades for a finite derivation. A reserve of length n uses
n points at a common grade. One point at the next grade can instead
provide all the points once the finite length has been chosen. -/
namespace OmegaY.PTO.Gap.Comp.Static
open Aux Function OmegaY.Keys
variable {D n i j k : ℕ} {X : Type} [LinearOrder X]

def top (D : ℕ) := 4*D+5

structure Stage (D : ℕ) (X : Type) [LinearOrder X] where
  W : Bands 0 (top D+4) X
  strong : Strong W
  sep : X
  first : sep < W.p
  room : 50 ≤ D
  P : ℕ → ℕ → Prop

namespace Stage
abbrev State (T : Stage D X) := World 0 X T.sep

def Edge (T : Stage D X) (i : ℕ) (x y : X) := T.W.R i (high 0 X) x y

variable {T : Stage D X} {w u z : T.State} {c x y : X} {f g : X → X}

omit [LinearOrder X] in
theorem support (s : Finset X) : Allocation.Supported (high 0 X) s :=
  fun j => Fin.elim0 j

omit [LinearOrder X] in
@[simp] theorem high_move (f : X → X) : move f (high 0 X) = high 0 X :=
  funext fun i => Fin.elim0 i

theorem Edge.lt (e : T.Edge i x y) : x < y := (T.W.valid e).2.2

theorem Edge.less (e : T.Edge i x y) (h : j < i) : T.Edge j x y :=
  T.strong.1 e (.inl h) (T.W.valid e).2.1

theorem Edge.later (e : T.Edge i x y) (a : T.Edge i y c) : T.Edge i x c :=
  T.strong.2 e a

def Chain (T : Stage D X) (w : T.State) (i : ℕ) : ℕ → X → Prop
  | 0,_ => True
  | n+1,b => ∃ x, w.Site x ∧ T.Edge i x b ∧ T.Chain w i n x

theorem Chain.lower (e : T.Chain w i n x) (l : k ≤ n) : T.Chain w i k x := by
  induction k generalizing n x with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,b,e,h⟩ := e
      exact ⟨a,b,e,ih h (by omega)⟩

theorem Chain.map (e : T.Chain w i n x) (b : World.Embed T.W w c u f)
    (xc : x < c) (s : x ∈ w.points) : T.Chain u i n (f x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,b',e,h⟩ := e
    have lt := e.lt.trans xc
    have a' := b.inner _ _ a x (World.mem_low.mpr ⟨b'.mem,lt⟩)
      (World.mem_low.mpr ⟨s,xc⟩) (support _) e
    rw [high_move] at a'
    exact ⟨_,b.sites a b' lt,a',ih h lt b'.mem⟩

theorem Chain.future (e : T.Chain w i n x) (b : World.Future T.W w x u f) :
    T.Chain u i n u.b := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨a,s,e,r⟩ := e
    have m := b.edge _ _ a (World.mem_low.mpr ⟨s.mem,e.lt⟩) (support _) e
    rw [high_move] at m
    exact ⟨_,b.sites _ s e.lt,m,r.map b.toEmbed e.lt s.mem⟩

def Pay (T : Stage D X) (w : T.State) (i n : ℕ) :=
  T.Chain w i (n+1) w.b ∨ ∃ s, w.Site s ∧ T.Edge (i+1) s w.b

theorem Pay.lower (e : T.Pay w i n) (l : k ≤ n) : T.Pay w i k :=
  e.imp_left (fun h => h.lower (by omega))

theorem Pay.start (e : T.Pay w (i+1) 0) (n : ℕ) : T.Pay w i n := by
  right
  rcases e with ⟨x,s,e,_⟩|⟨x,s,e⟩
  · exact ⟨x,s,e⟩
  exact ⟨x,s,e.less (Nat.lt_succ_self _)⟩

structure Flow (T : Stage D X) (w u : T.State) (f : X → X) (i : ℕ) :
    Prop extends World.Embed T.W w w.b u f where
  ends : ∀ j, j < i → ∀ x, w.Site x → T.Edge j x w.b → T.Edge j (f x) u.b

theorem copy_flow (a : World.Copy T.W w u f c i (high 0 X)) : T.Flow w u f i := by
  refine ⟨a.toEmbed,?_⟩
  intro j l x s e
  simpa only [Edge,high_move] using a.returns _ _ _ s.mem (support _) (.inl l) e

theorem Flow.down (a : T.Flow w u f i) (l : j ≤ i) : T.Flow w u f j :=
  ⟨a.toEmbed,fun _ h => a.ends _ (h.trans_le l)⟩

theorem Flow.thenFlow (a : T.Flow w u f i) (b : T.Flow u z g i) :
    T.Flow w z (g ∘ f) i :=
  ⟨a.toEmbed.follow b.toEmbed,fun _ l _ s e =>
    b.ends _ l _ (a.sites _ s e.lt) (a.ends _ l _ s e)⟩

theorem Flow.extend (a : T.Flow w u f i) (b : World.Embed T.W u u.b z id)
    (eq : z.b = u.b) : T.Flow w z f i := by
  refine ⟨a.toEmbed.follow b,?_⟩
  rw [eq]
  exact a.ends

end Stage
end OmegaY.PTO.Gap.Comp.Static
