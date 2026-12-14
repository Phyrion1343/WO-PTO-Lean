import OneYTruth.Gap.RowRecOrder

/-!
# The budget for one complete prefix

Use the limit level at a grid address as the pool. Its first successor
contains the pool as a parameter. The second successor contains the
new graph. Both levels precede every later grid address.
-/
namespace OmegaY.PTO.Gap.Thin.RowRec
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

variable {N : Num V} {G : PacketTower.Data H (k+2) N}
    {s t : Index H k r} {i j u v : U}

theorem open_row (G : PacketTower.Data H (k+2) N) (m : Mem V i G.d)
    {x : U} (l : Mem V x (G.L (G.start i))) :
    ∃ u, Mem V u (G.start i) ∧ Mem V x (G.L u) := by
  obtain ⟨a,c⟩ := G.stage _ m
  obtain ⟨_,_,r⟩ := G.rows _ (.inl c)
  have lim := (G.run.2.2.2.1 _ _ _ _ r).2.2.2.2.1
  have no : ¬∃ u, Levels.Before V u (G.start i) := by
    rintro ⟨u,h⟩
    obtain ⟨v,w,e⟩ := G.lim i m u h.1
    rcases h.2 _ e with d|rfl
    · exact irreflexive H _ ((PairLex.member_ord G.run.1 c).2 _ e _ w _ d)
    exact irreflexive H _ w
  obtain ⟨u,l,z,w,t,h,e⟩ := (lim ⟨fun q => q _ a,no⟩ x).mp l
  exact ⟨u,l,G.unique h ▸ e⟩

theorem closed_row (G : PacketTower.Data H (k+2) N) (m : Mem V i G.d) :
    Levels.History.Closed V (G.L (G.start i)) := by
  apply Levels.History.Room.closed H
  intro x y ex ey
  obtain ⟨u,f,b⟩ := open_row G m ex
  obtain ⟨v,h,d⟩ := open_row G m ey
  have c := (G.stage _ m).2
  have low (v) (l : Mem V v (G.start i)) := G.run.1.1 _ c _ l
  have both : ∃ z, Mem V z (G.start i) ∧ Mem V x (G.L z) ∧ Mem V y (G.L z) := by
    by_cases a : Mem V u v
    · exact ⟨v,h,G.nested _ _ a (.inl (low _ h)) _ b,d⟩
    by_cases l : Mem V v u
    · exact ⟨u,f,b,G.nested _ _ l (.inl (low _ f)) _ d⟩
    obtain rfl := HeadClock.compareIn H (PairLex.member_ord G.run.1 c) f h a l
    exact ⟨u,f,b,d⟩
  obtain ⟨z,g,p,q⟩ := both
  obtain ⟨v,w,h⟩ := G.successor m g
  obtain ⟨r,a,t⟩ := G.successor m w
  exact ⟨_,_,_,p,q,G.step (.inl (low _ w)) h,G.step (.inl (low _ a)) t,
    G.nested _ _ a (.inl c)⟩

theorem before_small {i j : X → U} (a : Term Γ i) (b : Term Γ j) :
    Def V Γ (fun x => Levels.Before V (i x) (j x)) :=
  (Def.mem a b).and (PacketTower.forall_mem b
    ((Def.mem (Term.snd _ _) (a.fst id)).or (Def.eq (Term.snd _ _) (a.fst id))))

namespace Schedule
variable (L : Schedule G r)

def tick (s : Index H k r) := G.start (L.map s)

theorem below (s : Index H k r) : Mem V (L.tick s) G.c := (G.stage _ (L.mem s)).2

theorem strict (l : s < t) : Mem V (L.tick s) (L.tick t) :=
  G.inc _ _ ((L.lt _ _).mpr l) (L.mem _)

def StepAt (s : Index H k r) (i j : U) :=
  Mem V i G.c ∧ Levels.Before V (L.tick s) i ∧ Mem V j G.c ∧ Levels.Before V i j

def Done (A : Raw (Tests V)) (s : Index H k r) :=
  ∃ i j, L.StepAt s i j ∧ ∃ g, Mem V g (G.L j) ∧ Valid A (read A g) s

theorem roomAt (s : Index H k r) : ∃ i j, L.StepAt s i j := by
  obtain ⟨z,m,a⟩ := L.room s
  have c := (G.stage z m).2
  obtain ⟨i,l,p⟩ := G.successor m (G.inc _ _ a m)
  obtain ⟨j,b,q⟩ := G.successor m l
  exact ⟨i,j,G.run.1.1 _ c _ l,p,G.run.1.1 _ c _ b,q⟩

theorem earlierAt (l : s < t) (p : L.StepAt s i j) : Mem V j (L.tick t) := by
  have up {u v : U} (m : Mem V u (L.tick t)) (v₀ : Mem V v G.c)
      (h : Levels.Before V u v) : Mem V v (L.tick t) := by
    obtain ⟨w,mw,f⟩ := G.successor (L.mem t) m
    have cw := G.run.1.1 _ (L.below t) _ mw
    have e : w = v := HeadClock.compareIn H G.run.1 cw v₀ (by
      intro l
      rcases h.2 _ l with a|rfl
      · exact irreflexive H _ (G.run.1.2 _ cw _ f.1 _ a)
      exact irreflexive H _ f.1) (by
      intro l
      rcases f.2 _ l with a|rfl
      · exact irreflexive H _ (G.run.1.2 _ v₀ _ h.1 _ a)
      exact irreflexive H _ h.1)
    exact e ▸ mw
  exact up (up (L.strict l) p.1 p.2.1) p.2.2.1 p.2.2.2

theorem tick_small {s : X → Index H k r} {i : X → U} (v : Var H Γ s) (l : Term Γ i) :
    Def V Γ (fun x => L.tick (s x) = i x) := by
  let m := Map.fst Γ (id : U → U)
  have q := PacketTower.exists_mem (Term.const G.d) ((L.small (v.comp m) (Term.snd _ _)).and
    (Def.entry (Term.const G.startGraph) (Term.snd _ _) (m.term l)))
  apply q.congr
  intro x
  constructor
  · rintro ⟨y,h,e,z⟩
    exact (G.startEntry _ (L.mem _) _).mp (e.symm ▸ z)
  exact fun e => ⟨_,L.mem _,rfl,(G.startEntry _ (L.mem _) _).mpr e⟩

theorem done_small (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A)) :
    Small H (L.Done A) := by
  intro X Γ s t
  let m := Map.fst Γ (id : U → U)
  let n := Map.fst (up Γ (id : U → U)) (id : U → U)
  let r := Map.fst (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let o := Map.fst (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  let α := Term.snd Γ (id : U → U)
  let β := Term.snd (up Γ (id : U → U)) (id : U → U)
  let γ := Term.snd (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let δ := Term.snd (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  let ε := Term.snd (up (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  have q := PacketTower.exists_mem (Term.const G.c) ((L.tick_small (t.comp m) α).and
    (PacketTower.exists_mem (Term.const G.c) ((before_small (n.term α) β).and
    (PacketTower.exists_mem (Term.const G.c) ((before_small (r.term β) γ).and
    (PacketTower.atLevel H G.g γ (PacketTower.exists_mem δ
      (valid_small P D (W := fun w : ((((X × U) × U) × U) × U) × U => read A w.2)
        (read_small A ε) (t.comp ((m.trans n).trans (r.trans o) |>.trans (Map.fst _ _)))))))))))
  let f : PacketTower.Family V G.c G.g G.last G.L := ⟨G.run,G.rows⟩
  apply q.congr
  intro x
  constructor
  · rintro ⟨y,_,e,i,b,p,j,c,v,a,l,g,mg,w⟩
    change L.tick (s x) = y at e
    subst y
    exact ⟨i,j,⟨b,p,c,v⟩,g,(f.iff (.inl c)).mp l ▸ mg,w⟩
  rintro ⟨i,j,⟨b,p,c,v⟩,g,mg,w⟩
  exact ⟨_,L.below _,rfl,i,b,p,j,c,v,_,(f.iff (.inl c)).mpr rfl,g,mg,w⟩

end Schedule
#print axioms closed_row
#print axioms Schedule.done_small
end OmegaY.PTO.Gap.Thin.RowRec
