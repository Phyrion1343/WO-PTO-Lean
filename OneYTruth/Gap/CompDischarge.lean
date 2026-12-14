import OneYTruth.Gap.CompLocalPrice

/-! Discharging private implications and universal quantifiers.
When the premise is a recursive call, the strict decrease is at the
first differing coordinate and does not compare the slot numbers. -/

namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


def At (T : Setup K r m D X) (w : T.State) (d : Bool) (M : Mode K r X)
    (v : Store K r m X) (p : F K r m) := T.Holds w d (label M v p)

def Demand (T : Setup K r m D X) (w : T.State) (M : Mode K r X)
    (v : Store K r m X) : F K r m → Prop
  | .atom _ => False
  | .imp p q => T.At w true M v p ∧ T.At w false M v q
  | .all s i p => ∃ b, Live w w.b s b ∧ T.At w false M (put v s i b) p

def Small (_T : Setup K r m D X) (M : Mode K r X) (p : F K r m) :=
    M = .outer ∨ p.shape.depth ≤ D

theorem supply {e : Prices.Price K X} (a : T.Flow w u f e)
    (ok : Ready w w.b v) (md : M.present w w.b)
    (l : T.At w d M v p) (lt : T.charge w d (label M v p) < e) :
    T.At u d (M.map f) (Store.map f v) p := by
  unfold At
  rw [a.toEmbed.label md ok]
  exact a.transport l lt

theorem clash (b : T.Small M p) (y : T.At w true M v p) (x : T.At w false M v p) :
    T.Win w := by
  apply Holds.send x y
  obtain ⟨_,_,s,_⟩ := x
  rcases b with rfl|h
  · exact ordinary_lt s
  exact local_cont s h

theorem discharge (md : M.present w w.b) (ok : Ready w w.b v)
    (b : T.Small M p) (a : T.At w true M v p) (h : T.Demand w M v p) :
    T.Win w := by
  unfold At at a
  obtain ⟨u,f,e,back,j⟩ := a.consume
  apply back.raise
  have lt (d) (z : Store K r m X) (s : Ready w w.b z) (q : F K r m)
      (l : q.shape.depth < p.shape.depth) :
      T.charge w d (label M z q) < T.compound w M p.shape.depth true := by
    cases M with
    | outer =>
      apply (T.public_lt _ _ _ _).trans
      apply T.fixed_lt
      unfold tick
      simp only [if_true]
      omega
    | localAt i t =>
      exact T.private_lt md.1 s l ((b.resolve_left (by simp)).trans (Nat.le_succ _)) i _
  cases p with
  | atom => exact h.elim
  | imp p q =>
    rw [Demand] at h
    exact j (supply e ok md h.1 (lt _ _ ok p (Nat.lt_succ_of_le (le_max_left _ _))))
      (supply e ok md h.2 (lt _ _ ok q (Nat.lt_succ_of_le (le_max_right _ _))))
  | all s i p =>
    obtain ⟨x,hx,a⟩ := h
    have l := e.live le_rfl (fun x hx lt => u.below _ (e.sites _ hx lt).mem) hx
    have g := supply e (ok.write hx _) md a (lt _ _ (ok.write hx _) p (Nat.lt_succ_self _))
    rw [Store.write] at g
    exact j _ l g

end OmegaY.PTO.Gap.Comp.Setup
