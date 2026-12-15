import OneYTruth.BareGap.Grade

/-! Transport using only strict earlier grades across the new seam. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

variable {B : Base r N m} {w u v : B.State L} {c a x y : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
open World

variable {p q : Grade r m}

def Grade.pass (p : Grade r m) (l : Fin r) (x : Dot (r+1) m) : Prop :=
  match p with
  | .lit _ => False
  | .top _ => True
  | .pin i a => l < i ∨ l = i ∧ x ≤ a

structure Flow (w u : B.State L) (f : Dot (r+1) m → Dot (r+1) m)
    (p : Grade r m) : Prop extends Rich w w.b u f where
  arms : ∀ l, ∀ x ∈ w.points, p.pass l x → Line l.val x x w.b → Line l.val (f x) (f x) u.b
  backEnd : ∀ l, ∀ x ∈ w.points, p.pass l x → Line l.val (f x) (f x) u.b → Line l.val x x w.b
  ends : ∀ q : Grade r m, q.Before p → q.In w.points → ∀ x ∈ w.points, q.Paid N x w.b →
    (q.move f).Paid N (f x) u.b

theorem cut (pos : 0 < r) (s : w.Site c) (e : p.Paid N c w.b) :
    ∃ u : B.State L, ∃ f, Flow w u f p ∧ w.tickets = u.tickets ∧
      u.b = c ∧ View w c u f ∧ ∀ x ∈ w.points, x < c → f x = x := by
  have := B.room
  cases p with
  | lit j =>
    obtain ⟨f,d,rev,b,_⟩ := bar_exact N w.below e.2
    obtain ⟨u,t,h,m⟩ := mirror s d
    refine ⟨_,_,⟨t.toRich,fun _ _ _ l => False.elim l,fun _ _ _ l => False.elim l,?_⟩,t.eq,h,m,d.fixed⟩
    rw [h]
    intro q l _ x hx a
    cases q with
    | lit k => exact ⟨a.1,b _ _ (a.1.trans_le (by omega)) (.inr ⟨rfl,l⟩) _ hx a.2⟩
    | _ => contradiction
  | pin i a =>
    obtain ⟨f,d,rev,b,g⟩ := line_exact N w.below e.2 e.1.tall.1
    obtain ⟨u,t,h,m⟩ := mirror s d
    refine ⟨_,_,⟨t.toRich,?_,?_,?_⟩,t.eq,h,m,d.fixed⟩
    · rw [h]
      intro l x hx t a'
      rcases t with lt|⟨rfl,le⟩
      · exact g _ _ hx (.inl lt) _ hx a'
      have b' := le.trans_lt e.1.lt
      rw [d.fixed x hx b']
      exact a'.before e.2 le b'
    · rw [h]
      intro l x hx t a'
      rcases t with lt|⟨rfl,le⟩
      · exact rev _ lt _ hx a'
      have b' := le.trans_lt e.1.lt
      rw [d.fixed x hx b'] at a'
      exact a'.trans (e.2.down a' le)
    rw [h]
    intro q l k x hx a
    cases q with
    | lit j => exact ⟨a.1,b _ _ (a.1.trans_le (by omega)) (.inr ⟨rfl,a.1⟩) _ hx a.2⟩
    | pin z y =>
      exact ⟨d.num _ _ (by omega) _ k _ hx a.1,
        g _ _ k (Or.imp (fun l => l) (fun h => ⟨congrArg Fin.val h.1,h.2⟩) l) _ hx a.2⟩
    | top => contradiction
  | top j =>
    obtain ⟨f,d,rev,b,g⟩ := bar_exact N w.below e.2
    obtain ⟨u,t,h,m⟩ := mirror s d
    refine ⟨_,_,⟨t.toRich,?_,?_,?_⟩,t.eq,h,m,d.fixed⟩
    · rw [h]; exact fun l _ hx _ => g _ l.isLt _ hx _ hx
    · rw [h]; exact fun l _ hx _ => rev _ l.isLt _ hx
    rw [h]
    intro q l k x hx a
    cases q with
    | lit z => exact ⟨a.1,b _ _ (a.1.trans_le (by omega)) (.inl pos) _ hx a.2⟩
    | pin i z => exact ⟨d.num _ _ (by omega) _ k _ hx a.1,g _ i.isLt _ k _ hx a.2⟩
    | top z => exact ⟨a.1,b _ _ a.1 (.inr ⟨rfl,l⟩) _ hx a.2⟩

theorem Flow.point (d : Flow w u f p) (hx : x ∈ w.points) : f x ∈ u.points :=
  d.points _ (by rwa [below_iff])

theorem Flow.support (d : Flow w u f p) (h : q.In w.points) : (q.move f).In u.points := by
  cases q with
  | pin => exact d.point h
  | _ => trivial

theorem Flow.castTop (d : Flow w u f (.top i)) (l : j ≤ i) : Flow w u f (.top j) := by
  refine ⟨d.toRich,d.arms,d.backEnd,fun q b => d.ends _ ?_⟩
  cases q with
  | top => exact Nat.lt_of_lt_of_le b l
  | _ => trivial

end OmegaY.PTO.Gap.Comp.Plane
