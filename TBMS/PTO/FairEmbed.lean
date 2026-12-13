import TBMS.PTO.FairOrder

/-! A coherent interpretation of every finite stage, preserving the two
public points and all positive atoms. -/
namespace TBMS.PTO.Fair

variable {L : Nat → Nat → Prop} {X : Type} {R : X → X → Prop}
  {s : Stage L} {n m b c x y : Nat} {f : Nat → X}

def extend (f : Nat → X) (g : Fin b → X) (c : Nat) (x : Nat) :=
  if l : x < b then g ⟨x,l⟩ else f (x-(b-c))

theorem extend_new {g : Fin b → X} (l : x < b) :
    extend f g c x = g ⟨x,l⟩ := dif_pos l

theorem extend_old {g : Fin b → X} (cb : c < b)
    (fix : ∀ a : Fin b, a.val < c → g a = f a.val) :
    extend f g c (old c b x) = f x := by
  by_cases l : x < c
  · rw [old_lt l,extend_new (l.trans cb)]
    exact fix _ l
  rw [old_ge (le_of_not_gt l),extend,dif_neg (by omega : ¬x+(b-c)<b),Nat.add_sub_cancel]

structure Reads (W : Static L R) (s : Stage L) (f : Nat → X) : Prop where
  inc : ∀ ⦃a b⦄, a < b → b < s.n → R (f a) (f b)
  facts : ∀ ⦃i a b⦄, s.A i a b → W.edge i (f a) (f b)
  left : f (s.pos 0) = W.p
  right : f (s.pos 1) = W.E

theorem seed_reads (W : Static L R) : ∃ f, Reads W (start L) f := by
  let f := fun i : Nat => if i = 0 then W.p else W.E
  refine ⟨f,?_,?_,rfl,rfl⟩
  · intro i j ij jn
    change j < 2 at jn
    rw [show i = 0 by omega,show j = 1 by omega]
    exact W.lt
  · rintro i a b ⟨_,rfl,rfl⟩
    exact W.initial _

variable [IsStrictTotalOrder X R] {W : Static L R}

theorem Reads.advance (a : Reads W s f) (d : s.Move) :
    ∃ f', Reads W d.result f' ∧ ∀ x, f' (old d.c d.u x) = f x := by
  have fs : ∀ i j : Fin d.u, i < j → R (f i.val) (f j.val) := fun i j ij =>
    a.inc ij (j.isLt.trans d.un)
  have bd : ∀ j : Fin d.u, R (f j.val) (f d.u) := fun j => a.inc j.isLt d.un
  obtain ⟨g,gs,gb,fix,inn,ends⟩ := W.reflect (fun j : Fin d.u => f j.val)
    ⟨d.c,d.cu⟩ (Finset.range s.n) fs bd (a.facts d.ok.2.2)
  let f' := extend f g d.c
  have keep (x : Nat) : f' (old d.c d.u x) = f x := extend_old d.cu fix
  have init : (fun j : Fin d.u => f' j.val) = g := funext fun j => extend_new j.isLt
  obtain ⟨_,hp,hE⟩ := s.good.valid s.pulse
  refine ⟨f',⟨?_,?_,?_,?_⟩,keep⟩
  · intro i j ij jn
    have cb := d.cu
    change j < s.n + (d.u-d.c) at jn
    by_cases jb : j < d.u
    · rw [show f' j = g ⟨j,jb⟩ from extend_new jb,
        show f' i = g ⟨i,ij.trans jb⟩ from extend_new (ij.trans jb)]
      exact gs _ _ ij
    have jn' : j-(d.u-d.c) < s.n := by omega
    unfold f' extend
    rw [dif_neg jb]
    split
    · next hi =>
      rcases lt_or_eq_of_le (show d.c ≤ j-(d.u-d.c) by omega) with l|e
      · exact _root_.trans (gb ⟨i,hi⟩) (a.inc l jn')
      · rw [← e]
        exact gb _
    · exact a.inc (by omega) jn'
  · intro k x y h
    cases h with
    | keep e => rw [keep,keep]; exact a.facts e
    | @copy i x y e yu =>
      have ⟨l,xy,_⟩ := s.good.valid e
      have post := inn k (Finset.mem_range.mpr l) ⟨x,xy.trans yu⟩ ⟨y,yu⟩ (a.facts e)
      rw [← init] at post
      exact post
    | @endpoint i x e l =>
      have ⟨r,xu,_⟩ := s.good.valid e
      have post := ends k (Finset.mem_range.mpr r) l ⟨x,xu⟩ (a.facts e)
      rw [← init] at post
      rw [keep]; exact post
    | weak e _ l => rw [keep,keep]; exact W.weaken (a.facts e) l
    | trans e t => rw [keep,keep]; exact W.trans (a.facts e) (a.facts t)
    | publicEdge _ => rw [keep,keep,a.left,a.right]; exact W.initial _
  · rw [d.position (show 0 < s.n by omega),keep,a.left]
  · rw [d.position (show 1 < s.n by omega),keep,a.right]

structure Family (W : Static L R) where
  f : Nat → Nat → X
  reads : ∀ m, Reads W (atTime L m) (f m)
  coherent : ∀ m x, f (m+1) (old (event L m).c (event L m).u x) = f m x

theorem buildFamily (W : Static L R) : Nonempty (Family W) := by
  let St := fun m => {f : Nat → X // Reads W (atTime L m) f}
  obtain ⟨e,h⟩ := seed_reads W
  have move (m : Nat) (a : St m) :
      ∃ b : St (m+1), ∀ x, b.val (old (event L m).c (event L m).u x) = a.val x := by
    obtain ⟨f,v,p⟩ := a.property.advance (event L m)
    exact ⟨⟨f,v⟩,p⟩
  let d : ∀ m, St m := Nat.rec (motive := St) ⟨e,h⟩ (fun m a => (move m a).choose)
  exact ⟨fun m => (d m).val,fun m => (d m).property,fun m => (move m (d m)).choose_spec⟩

namespace Family
variable {W : Static L R} (d : Family W)

noncomputable def atStage (m x : Nat) := d.f m ((atTime L m).pos x)
noncomputable def value (x : Nat) := d.atStage x x

omit [IsStrictTotalOrder X R] in
theorem later (l : m ≤ n) (h : x < (atTime L m).n) : d.atStage n x = d.atStage m x := by
  induction l with
  | refl => rfl
  | @step n l ih =>
    have xn := h.trans_le ((width (L:=L)).monotone l)
    unfold atStage
    rw [next,(event L n).position xn,d.coherent]
    exact ih

omit [IsStrictTotalOrder X R] in
theorem agrees (h : x < (atTime L m).n) : d.value x = d.atStage m x := by
  rcases le_total m x with l|l
  · exact d.later l h
  · exact (d.later l (born L x)).symm

omit [IsStrictTotalOrder X R] in
theorem inc (l : Lt L x y) : R (d.value x) (d.value y) := by
  obtain ⟨m,a,b,t⟩ := l
  rw [d.agrees a,d.agrees b]
  exact (d.reads m).inc t ((atTime L m).slot b)


noncomputable def embedding : Lt L ↪r R where
  toFun := d.value
  inj' := by
    intro x y e
    rcases lt_total L x y with h|h|h
    · have p := d.inc h
      rw [e] at p
      exact (irrefl _ p).elim
    · exact h
    · have p := d.inc h
      rw [e] at p
      exact (irrefl _ p).elim
  map_rel_iff' := by
    intro x y
    refine ⟨fun e => ?_,d.inc⟩
    rcases lt_total L x y with h|rfl|h
    · exact h
    · exact (irrefl _ e).elim
    · exact (irrefl _ (_root_.trans e (d.inc h))).elim

end Family

theorem embed (W : Static L R) : Nonempty (Lt L ↪r R) := by
  obtain ⟨d⟩ := buildFamily W
  exact ⟨d.embedding⟩

omit [IsStrictTotalOrder X R] in
theorem ordered [IsWellOrder X R] (W : Static L R) : IsWellOrder Nat (Lt L) := by
  obtain ⟨e⟩ := embed W
  exact e.isWellOrder

end TBMS.PTO.Fair
#print axioms TBMS.PTO.Fair.embed
#print axioms TBMS.PTO.Fair.ordered
