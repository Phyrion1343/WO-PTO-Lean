import OneYTruth.Gap.CompScript

/-! Real comprehension, both implications. Each instance gets a new
registration, and its parameter environment is strictly earlier. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function
variable {K r m D n i j : ℕ} {X : Type} {v : Store K r m X} {p : F K r m}

theorem unchanged {s : Kind} (free : ¬ p.free s i) (a : Arg (Real K r m X) X s) :
    Agree p (put v s i a) v := by
  intro t y hy
  have e : ¬(s = t ∧ y = i) := by
    rintro ⟨rfl,rfl⟩
    exact free hy
  cases s <;> cases t <;> simp only [get,put,true_and] at * <;>
    first | rfl | rw [update_of_ne e]

abbrev joined (c : X) (p : F K r m) (i j : ℕ) (v : Store K r m X) :=
  put v .set j (registered c p i v)

abbrev row (c : X) (p : F K r m) (i j n : ℕ) (v : Store K r m X) :=
  put (joined c p i j v) .num i n

theorem row_map (c) (i j n) (f : X → X) :
    Store.map f (row c p i j n v) = row (f c) p i j n (Store.map f v) := by
  rw [row,joined,Store.write,Store.write]
  rfl

theorem row_eq (c) (i j n) (free : ¬p.free .set j) :
    Agree p (row c p i j n v) (put v .num i n) :=
  unchanged (v:=put v .num i n) free (registered c p i v)

namespace Setup
variable [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u : T.State} {c : X}

omit [WellFoundedLT X] in
theorem row_ready (m : T.Mark w c p) (a : Ready w c v) (i j n) :
    Ready w w.b (row c p i j n v) :=
  ((a.widen m.edge.lt.le).write (s:=.set) (z:=registered c p i v) (reg_live m.toSite a p i) j).write
    (s:=.num) (z:=n) trivial i

omit [WellFoundedLT X] in
theorem row_mem :
    label .outer (row c p i j n v) (.atom (.mem i j)) =
      Tag.member n (registered c p i v) := by
  simp [label,evalAtom,row,joined,put]

theorem comp_row (m : T.Mark w c p) (a : Ready w c v) (free : ¬p.free .set j)
    (h : T.Loss 7 w)
    (k : T.data.has w false (row c p i j n v) ((F.atom (.mem i j)).iff p)) : False := by
  have b := row_ready m a i j n
  obtain ⟨u,f,route,l,left|right⟩ := h.both b k
  · obtain ⟨_,g,flow,o,y⟩ := l.opened (p:=.imp (.atom (.mem i j)) p) (route.ready b) trivial left
    have e := routeTrans route flow
    have key := routeMark e m
    have ok := routePrior e m.toSite a
    rw [Store.compose,row_map] at y
    apply o.loss
    apply unpack key ok (i:=i) (n:=n)
    · rw [← row_mem (j:=j)]
      exact y.1
    exact Holds.cast y.2 ((row_eq _ i j n free).label _)
  · obtain ⟨_,g,flow,o,y⟩ := l.opened (p:=.imp p (.atom (.mem i j))) (route.ready b) trivial right
    have e := routeTrans route flow
    have key := routeMark e m
    have ok := routePrior e m.toSite a
    rw [Store.compose,row_map] at y
    apply o.loss
    apply pack o.pay key ok (i:=i) (n:=n)
    · rw [← row_mem (j:=j)]
      exact y.2
    exact Holds.cast y.1 ((row_eq _ i j n free).label _)

theorem comprehension (T : Setup K r m D X) (i j : ℕ) (p : F K r m) (free : ¬p.free .set j) :
    T.data.supplies (F.compre i j p) := by
  refine ⟨13,?_⟩
  intro w v pay ok k
  obtain ⟨u,f,c,s,m⟩ := mark_new pay p
  apply s.raise
  by_contra no
  have loss : T.Loss 12 u := ⟨s.pay,no⟩
  have a := s.prior ok
  have b := s.toEmbed.ready ok
  have real : Live u u.b .set (registered c p i (Store.map f v)) := reg_live m.toSite a p i
  have l := (s.push (show r+2 ≤ r+4 by omega)).has ok k
  obtain ⟨z,g,r,o,t⟩ := loss.witness (s:=.set) (i:=j)
    (p:=.all .num i ((F.atom (.mem i j)).iff p)) b l real
  have v' := b.write (s:=.set) real j
  obtain ⟨_,h,d,y,k'⟩ := o.neg (r.ready v') t
  obtain ⟨_,l,e,ls,n,_,n'⟩ := y.opened (p:=.all .num i ((F.atom (.mem i j)).iff p))
    (d.ready (r.ready v')) trivial k'
  have path := routeTrans (routeTrans r d) e
  refine comp_row (routeMark path m) (routePrior path m.toSite a) free ls (i:=i) (n:=n) ?_
  rw [← row_map]
  simp only [row,Store.write,Store.compose,next,id_eq,Real.comp] at n' ⊢
  exact n'

#print axioms comprehension
end Setup
end OmegaY.PTO.Gap.Comp
