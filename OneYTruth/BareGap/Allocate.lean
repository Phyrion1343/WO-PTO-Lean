import OneYTruth.BareGap.Make

/-! Realize a depth-bounded logical allocation without assuming that incoming ordinal names are armed. -/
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
theorem allocate (d : Bool) (p : F 0 r 3) (callable : Callable d p) (size : p.shape.depth ≤ D)
    (pay : Budget w j (n+1)) (high : cap D ≤ j) (ok : Ready w w.b v)
    (body : ∀ u f, Flow w u f (.top j) → Budget u j n →
      T.data.demand u d (Store.map f v) p → T.Win u)
    (next : ∀ u f, Flow w u f (.top j) → Budget u j n →
      T.data.has u d (Store.map f v) p → T.Win u) : T.Win w := by
  apply create pay high d (label .outer v p) (by rwa [label_level])
    (fun _ _ _ a => physical (M:=.outer) a ok trivial p)
  · intro u f _
    cases p with
    | imp | all => exact ⟨trivial,fun _ => trivial⟩
    | atom a =>
      cases d with
      | true => exact False.elim callable
      | false =>
        refine ⟨?_,by simp⟩
        cases a with
        | bot | mem => trivial
        | _ => simp only [label,evalAtom,Tag.bit]; split <;> trivial
  · intro u f flow pay
    rw [← flow.toEmbed.label (M:=.outer) trivial ok]
    have h := body u f flow pay
    cases d with
    | false => exact h
    | true =>
      cases p with
      | atom => exact False.elim callable
      | imp => exact fun a b => h ⟨a,b⟩
      | all => exact fun a b c => h ⟨a,b,c⟩
  · intro u f flow pay val
    rw [← flow.toEmbed.label (M:=.outer) trivial ok] at val
    exact next u f flow pay val


theorem unit (pay : Budget w (cap D) 1) (h : T.Holds w false .unit) : T.Win w := by
  apply create pay le_rfl true .unit (Nat.zero_le _) (fun _ _ _ _ => trivial) (fun _ _ _ => ⟨trivial,fun _ => trivial⟩)
    (fun _ _ _ _ => trivial)
  intro u f a _ val
  exact (all a h le_rfl).send val

theorem issue (pay : Budget w (cap D) 1) (ticket : n ∈ w.tickets)
    (h : T.Holds w false (.member n .outside)) : T.Win w := by
  apply create pay le_rfl true (.member n .outside) (Nat.zero_le _) (fun _ _ _ _ => trivial) (fun _ _ _ => ⟨trivial,fun _ => trivial⟩)
  · exact fun _ _ a _ => a.tickets ticket
  intro u f a _ val
  exact (all a h le_rfl).send val


end Kit

end OmegaY.PTO.Gap.Comp.Plane
