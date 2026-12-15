import OneYTruth.BareGap.Price

/-! A positive compound label accepts subformula claims in the same mode. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}
variable [WellFoundedLT (Dot (r+1) m)]
def At (T : Kit D r m) (w : T.State) (d : Bool) (M : Mode 0 r (Dot (r+1) m))
    (v : Store 0 r 3 (Dot (r+1) m)) (p : F 0 r 3) := T.Holds w d (label M v p)

def Demand (T : Kit D r m) (w : T.State) (M : Mode 0 r (Dot (r+1) m))
    (v : Store 0 r 3 (Dot (r+1) m)) : F 0 r 3 → Prop
  | .atom _ => False
  | .imp p q => T.At w true M v p ∧ T.At w false M v q
  | .all s i p => ∃ b, Live w w.b s b ∧ T.At w false M (put v s i b) p


theorem At.size (h : T.At w d M v p) : p.shape.depth ≤ D := by
  have s := h.1
  rwa [label_level] at s

theorem clash (y : T.At w true M v p) (x : T.At w false M v p) : T.Win w :=
  Holds.send x y

theorem supply (e : Flow w u f (rate w true n M))
    (ok : Ready w w.b v) (md : M.present w w.b)
    (h : T.At w d M v p) (l : p.shape.depth < n) (b : n ≤ D) :
    T.At u d (M.map f) (Store.map f v) p := by
  unfold At
  rw [e.toEmbed.label md ok]
  apply carry e h (below_rate md ok l b d)
  cases p with
  | all | imp => rfl
  | atom t =>
    cases t with
    | call j t y =>
      rw [label,evalAtom]
      split
      · next a =>
        apply e.armed (l:=j) (a:=(v.ord ∘ t) 0) (ok.key t 0).1
        cases M with
        | outer => trivial
        | localAt i o =>
          have g := query_lt (ok.key t) md.1 a (Fin.last _) (index D n true)
          exact Or.imp_right (fun h => ⟨h.1,h.2.le⟩) g
      rfl
    | bot | mem => rfl
    | _ => simp only [label,evalAtom,Tag.bit]; split <;> rfl

theorem discharge (md : M.present w w.b) (ok : Ready w w.b v)
    (a : T.At w true M v p) (h : T.Demand w M v p) :
    T.Win w := by
  have size := a.size
  unfold At at a
  obtain ⟨u,f,e,back,j⟩ := a.take
  apply back.raise
  cases p with
  | atom => exact h.elim
  | imp p q =>
    rw [Demand] at h
    exact j (supply e ok md h.1 (Nat.lt_succ_of_le (le_max_left _ _)) size)
      (supply e ok md h.2 (Nat.lt_succ_of_le (le_max_right _ _)) size)
  | all s i p =>
    obtain ⟨x,hx,a⟩ := h
    have l := e.live le_rfl (fun x hx lt => u.below _ (e.sites _ hx lt).mem) hx
    have g := supply e (ok.write hx _) md a (Nat.lt_succ_self _) size
    rw [Store.write] at g
    exact j _ l g

end Kit

end OmegaY.PTO.Gap.Comp.Plane
