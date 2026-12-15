import OneYTruth.BareGap.Invoke

/-! Allocation with a fixed price for each countable family of budgets. -/
namespace OmegaY.PTO.Gap.Comp.Static
open Aux Function OmegaY.Keys
variable {D n i j k : ℕ} {X : Type} [LinearOrder X]
namespace Stage
variable {T : Stage D X} {w u z : T.State} {c x y : X} {f g : X → X}
variable {p q : F 0 0 0} {v v' : Store 0 0 0 X} {d : Bool} {t t' : Tag 0 0 0 X}

theorem Spawn.raise (a : T.Spawn w u f j n x) (h : T.Win u) : T.Win w :=
  by unfold Win; rw [a.eq]; exact Answer.raise h a.lt.le

theorem Spawn.prior (a : T.Spawn w u f j n x) (ok : Ready w w.b v) :
    Ready u x (Store.map f v) := by
  intro s i
  have m := a.live le_rfl (fun z hz _ => a.after _ hz.mem) (ok s i)
  cases s <;> exact m

theorem Spawn.physical (a : T.Spawn w u f j n x) (ok : Ready w w.b v) (p : F 0 0 0) :
    T.Physical u x ((label .outer v p).map f) := by
  rw [← a.toEmbed.label (M:=.outer) trivial ok]
  have r := a.prior ok
  cases p with
  | imp | all => exact ⟨trivial,r.prior _⟩
  | atom b =>
    cases b with
    | call z => exact Fin.elim0 z
    | bot => trivial
    | mem i y => exact r .set y
    | _ => simp only [label,evalAtom,Tag.bit]; split <;> trivial

variable [WellFoundedLT X]
theorem create (pay : T.Pay w j (n+1)) (h : top D ≤ j)
    (d : Bool) (t : Tag 0 0 0 X) (size : level t ≤ D)
    (live : ∀ u f x, T.Spawn w u f j n x → T.Physical u x (t.map f))
    (body : ∀ u f, T.Flow w u f j → T.Pay u j n →
      T.Consume u (T.Holds u) d (t.map f))
    (next : ∀ u f, T.Flow w u f j → T.Pay u j n →
      T.Holds u d (t.map f) → T.Win u) : T.Win w := by
  unfold top at h
  obtain ⟨u,f,x,a⟩ := spawn (by omega : 0 < j) pay
  apply a.raise
  apply next u f a.toFlow a.pay
  have l : fee d (t.map f) < j - 1 := by
    cases d <;> simp [fee,level_map,tick] <;> omega
  refine ⟨_,World.ordinal a.new,live _ _ _ a,by rwa [level_map],a.edge.less l,
    _,Same.atom _,good_iff.mpr ?_⟩
  intro z g e
  rw [Tag.compose]
  obtain ⟨l,r⟩ := a.stored _ _ e
  exact body _ _ l r

theorem allocate (d : Bool) (p : F 0 0 0) (callable : Callable d p) (size : p.shape.depth ≤ D)
    (pay : T.Pay w j (n+1)) (high : top D ≤ j) (ok : Ready w w.b v)
    (body : ∀ u f, T.Flow w u f j → T.Pay u j n →
      T.data.demand u d (Store.map f v) p → T.Win u)
    (next : ∀ u f, T.Flow w u f j → T.Pay u j n →
      T.data.has u d (Store.map f v) p → T.Win u) : T.Win w := by
  apply create pay high d (label .outer v p) (by rwa [label_level])
    (fun _ _ _ a => a.physical ok _)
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


theorem unit (pay : T.Pay w (top D) 1) (h : T.Holds w false .unit) : T.Win w := by
  apply create pay le_rfl true .unit (Nat.zero_le _) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
  intro u f a _ val
  exact (a.all h le_rfl).send val cheaper

theorem issue (pay : T.Pay w (top D) 1) (ticket : n ∈ w.tickets)
    (h : T.Holds w false (.member n .outside)) : T.Win w := by
  apply create pay le_rfl true (.member n .outside) (Nat.zero_le _) (fun _ _ _ _ => trivial)
  · exact fun _ _ a _ => a.tickets ticket
  intro u f a _ val
  exact (a.all h le_rfl).send val cheaper

#print axioms allocate
end Stage
end OmegaY.PTO.Gap.Comp.Static
