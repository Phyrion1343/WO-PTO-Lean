import OneYTruth.Gap.CompOverlay

/-! A guarded copy retains the old state and makes a second set of
ordinary public values and names accessible before the guarding block.
The public key need not be fixed: transitivity uses its moved price. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {c x : X} {f g : X → X}
  {p : F K r m} {d : Bool} {v : Store K r m X}

structure Mark (T : Setup K r m D X) (w : T.State) (c : X) (p : F K r m) :
    Prop extends World.Site w c where
  edge : T.Edge (T.guard p) c w.b
  key : T.inWorld w (T.guard p)

theorem Flow.mark {q} (a : T.Flow w u f q)
    (l : r+2 ≤ (ofLex q).1) (m : T.Mark w c p) : T.Mark u (f c) p := by
  have needed : T.guard p < q :=
    Prod.Lex.lt_iff.mpr (.inl ((Nat.lt_succ_self (r+1)).trans_le l))
  have e := a.ends _ needed _ m.toSite m.edge m.key
  have h : T.guard p = relabel f (T.guard p) := fixed_map a.toEmbed _ _ m.key
  rw [← h] at e
  refine ⟨a.sites _ m.toSite m.edge.lt,e,?_⟩
  rw [h]
  exact World.support_map m.key (fun _ l => a.points _ (by rwa [World.below_iff]))

theorem routeMark (a : T.Route w u f) (m : T.Mark w c p) : T.Mark u (f c) p :=
  a.mark (show r+2 ≤ r+4 by omega) m

variable [WellFoundedLT X]

theorem mark_new (pay : T.data.pay (n+1) w) (p : F K r m) :
    ∃ u f x, T.Spawn w u f (T.ordBudget (n+1)) (T.ordBudget n) x ∧ T.Mark u x p := by
  obtain ⟨u,f,x,a,key,_⟩ := spawn_static pay (T.fixed_lt (r+4) (Nat.lt_succ_self n))
    (4*p.shape.depth+2)
  have l : T.guard p < T.ordBudget n :=
    Prod.Lex.lt_iff.mpr (.inl (show r+1 < r+4 by omega))
  have s := World.ordinal a.new
  exact ⟨u,f,x,a,s,a.edge.less l (T.fixed_fit _ _ s.high),fixed_in _ (World.lower key)⟩

theorem WorldCopy_form (a : World.Embed T.W w w.b u f)
    (ok : Ready w w.b v) :
    label .outer (Store.map f v) p = (label .outer v p).map f :=
  a.label (M:=.outer) trivial ok _

theorem Holds.physical (h : T.Holds w d (label .outer v p)) :
    ∃ z, T.Physical w z (label .outer v p) := by
  obtain ⟨x,_,a,_⟩ := h
  exact ⟨_,a⟩

theorem Holds.ordinary (h : T.Holds w false (label .outer v p))
    (a : T.Holds w true (label .outer v p)) : T.Win w := by
  obtain ⟨_,s⟩ := h.physical
  exact h.send a (ordinary_lt s)

theorem forward (e : World.Embed T.W w w.b u id)
    (a : T.Holds w d (label .outer v p)) (early : T.Edge (T.guard p) w.b u.b) :
    T.Holds u d (label .outer v p) := by
  have h := a.map e
  rw [Tag.ident] at h
  apply h
  intro z s rel key
  rw [relabel_id,id_eq]
  exact rel.later (early.less (T.public_lt w d v p) (fit_later rel.fit rel.lt.le))

theorem copy_public (m : T.Mark w c p) (ok : Ready w w.b v)
    (a : T.Holds w d (label .outer v p)) :
    ∃ u f, World.Rebase T.W w u id ∧ u.b = w.b ∧ T.Route w u id ∧
      World.Embed T.W w w.b u f ∧ (∀ z ∈ w.points, z < c → f z = z) ∧
      (∀ z ∈ w.points, f z < c) ∧ T.Holds u d (label .outer (Store.map f v) p) := by
  obtain ⟨z,f,h⟩ := World.copy T.W m.toSite m.edge
  obtain ⟨u,e,b,g⟩ := World.overlay h m.toSite
  have route : T.Route w u id := by
    refine ⟨e.toEmbed,?_⟩
    intro q _ y _ edge _
    rwa [relabel_id,id_eq,b]
  have l : T.Edge (T.guard p) z.b u.b := by rw [h.endpoint,b]; exact m.edge
  have val := (copy_flow (T.guard p) h).form ok a (T.public_lt w d v p)
  exact ⟨u,f,e,b,route,h.toEmbed.follow g,h.fixed,
    fun _ z' => (z.below _ (h.point z')).trans_eq h.endpoint,forward g val l⟩

end OmegaY.PTO.Gap.Comp.Setup
