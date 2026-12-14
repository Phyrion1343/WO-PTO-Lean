import OneYTruth.Gap.CompDebit

/-! Realization of ordinal induction. The smaller ordinal appears
only after a negative universal is opened. Keep its moved physical
address as the new measure, and reset the reserve on that block. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j k : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u z : T.State} {a b x : X} {f g : X → X}
  {v : Store K r m X} {d : Bool} {p q : F K r m}

abbrev ante (i j : ℕ) (p : F K r m) :=
  F.all .ord i (.imp (.atom (.below i j)) p)
abbrev post (i j : ℕ) (p : F K r m) :=
  F.all .ord i (.imp (.atom (.same i j)) p)
abbrev progress (i j : ℕ) (p : F K r m) :=
  F.all .ord j ((ante i j p).imp (post i j p))

theorem sameCase (l : T.Debit 4 w a) (ne : i ≠ j) (free : ¬p.free .ord j)
    (ok : Ready w w.b v)
    (h : T.data.has w true (put v .ord j a) (post i j p))
    (t : T.data.has w false (put v .ord i a) p) : False := by
  have b := ok.write (s:=.ord) (z:=a) (name l.ord) j
  have b' := b.write (s:=.ord) (z:=a) (name l.ord) i
  obtain ⟨u,f,r,y,k⟩ := l.inst (s:=.ord) (y:=a) b h (name l.ord)
  obtain ⟨z,g,e,o,q|q⟩ := y.arrow (r.ready b') k
  · apply o.unit
    change T.Holds z false (.bit _) at q
    rw [Store.compose,Tag.bit_eq] at q
    · exact q
    · simp [Store.map,ren,Ren.act,put,ne.symm]
  · have val : T.data.has w false (put (put v .ord j a) .ord i a) p :=
      Holds.cast t ((ignore_y free v i a a).symm.label _)
    exact o.loss (Holds.ordinary (e.val (r.ready b') (r.val b' val)) q)

theorem smallerCase (l : T.Debit 4 w a) (ne : i ≠ j) (free : ¬p.free .ord j)
    (ok : Ready w w.b v)
    (t : T.data.has w false (put v .ord j a) (ante i j p)) :
    ∃ u f x, T.Path w u f ∧ T.Debit 7 u x ∧ x < a ∧
      T.data.has u false (put (Store.map f v) .ord i x) p := by
  have b := ok.write (s:=.ord) (z:=a) (name l.ord) j
  obtain ⟨u,f,r,y,x,ox,k⟩ := l.opened (p:=ante i j p) b trivial t
  obtain ⟨z,g,e,o,q⟩ := y.opened (p:=.imp (.atom (.below i j)) p)
    ((r.ready b).write (s:=.ord) (z:=x) ox i) trivial k
  simp only [Store.write,next,Store.compose] at q
  have d : g x < g (f a) := by
    by_contra no
    apply o.loss
    have pos := q.1
    change T.Holds z true (.bit _) at pos
    rw [Tag.bit_ne] at pos
    · exact pos.finish
    · simpa [put,ne.symm] using no
  have lt : g x < a := d.trans_le ((r.trans e).le _ (by
    rw [World.below_iff]
    exact (World.ordinal l.ord).mem))
  have room : 7+1 ≤ Prices.width D := by
    have := T.space
    unfold Prices.width
    omega
  exact ⟨z,_,_,r.trans e,o.reset (path_ord e.toEmbed ox.1) d room,lt,
    Holds.cast q.2 ((ignore_y free _ i (g x) (g (f a))).label _)⟩

theorem ordinalLoop (l : T.Debit 7 w a) (ne : i ≠ j) (free : ¬p.free .ord j)
    (ok : Ready w w.b v) (h : T.data.has w true v (progress i j p))
    (t : T.data.has w false (put v .ord i a) p) : False := by
  have wf : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
  induction a using wf.induction generalizing w v with
  | h a ih =>
    obtain ⟨u,f,b,d,q⟩ := l.inst (s:=.ord) (y:=a) ok h (name l.ord)
    obtain ⟨z,g,e,o,y⟩ := d.arrow (b.ready (ok.write (s:=.ord) (z:=a) (name l.ord) j)) q
    rw [Store.compose,Store.write] at y
    have step := b.trans e
    have r := step.ready ok
    rcases y with y|y
    · obtain ⟨_,s,x,path,low,lt,k⟩ := smallerCase o ne free r y
      have m : x < a := lt.trans_le (step.le _ (by
        rw [World.below_iff]
        exact (World.ordinal l.ord).mem))
      exact ih x m low (path.ready r) (path.val r (step.val ok h)) k
    · have v := step.val (ok.write (s:=.ord) (z:=a) (name l.ord) i) t
      rw [Store.write] at v
      exact sameCase o ne free r y v

theorem ordInd (T : Setup K r m D X) (i j) (p : F K r m) (ne : i ≠ j)
    (free : ¬p.free .ord j) : T.data.supplies (F.induction i j p) := by
  refine ⟨2,?_⟩
  intro w v pay ok h
  by_contra no
  have l : T.Loss 2 w := ⟨pay,no⟩
  obtain ⟨u,f,b,y,q⟩ := l.opened (p:=F.induction i j p) ok trivial h
  obtain ⟨z,g,e,o,x,lx,k⟩ := y.opened (p:=.all .ord i p) (b.ready ok) trivial q.2
  have lower : T.fee z x (7+1) < T.ordBudget 0 :=
    Prod.Lex.lt_iff.mpr (.inl (show r+2 < r+4 by omega))
  obtain ⟨s,a,c,step,_⟩ := spawn_fee o.pay lx.1 lower 0
  apply o.loss
  apply step.raise
  by_contra nod
  have room : 7+1 ≤ Prices.width D := by
    have := T.space
    unfold Prices.width
    omega
  have low : T.Debit 7 s (a x) := ⟨path_ord step.toEmbed lx.1,step.pay,room,nod⟩
  have ready := e.ready (b.ready ok)
  have path := step.path (show r+2 ≤ r+4 by omega)
  have val := path.val (ready.write (s:=.ord) (z:=x) lx i) k
  rw [Store.write] at val
  exact ordinalLoop low ne free (path.ready ready)
    (path.val ready (routeVal e (b.ready ok) q.1)) val

#print axioms ordInd
end OmegaY.PTO.Gap.Comp.Setup
