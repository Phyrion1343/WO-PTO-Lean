import OneYTruth.ACA.GeoNumbers

/-!
# Coded iterates in a Henkin arithmetic

Internal iteration is proved by induction on codes for finite histories.
An external Nat-indexed sequence would not suffice for a nonstandard
number sort. The choice used below is least number choice on graphs.
-/
namespace OneY.PairPTO.ACA.Geo
variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}

namespace Model
variable (M : Model N)

private def History (f : N → N) (a k c : N) : Prop :=
  M.atIndex c 0 = a ∧
  ∀ i, i < k → M.atIndex c (M.S i) = f (M.atIndex c i)

private theorem hist {f : N → N} (hf : Fn M f) (a : N) :
    Bin M (M.History f a) := by
  intro k c hk hc
  refine ((hc.idx (M.K 0)).eq (M.K a)).and ?_
  apply M.all (p := fun j i => i < k j → M.atIndex (c j) (M.S i) = f (M.atIndex (c j) i))
  intro j i hj hi
  exact (hi.lt (hk.comp hj)).imp (((hc.comp hj).idx hi.succ).eq (hf.comp ((hc.comp hj).idx hi)))

private theorem hist_exists {f : N → N} (hf : Fn M f) (a : N) (k : N) :
    ∃ c, M.History f a k c := by
  have test : Ad M (fun i => ∃ c, M.History f a i c) :=
    M.proj (p := M.History f a) (M.hist hf a)
  refine M.ind test ?_ ?_ k
  · obtain ⟨c,h,_⟩ := M.append 0 0 a
    exact ⟨c,h,fun i l => (not_lt_of_ge (M.zero i) l).elim⟩
  · rintro i ⟨c,init,step⟩
    obtain ⟨d,hd,pre⟩ := M.append c (M.S i) (f (M.atIndex c i))
    refine ⟨d,(pre 0 (M.lt_next_iff.mpr (M.zero i))).trans init,fun j l => ?_⟩
    rw [pre j l]
    rcases M.cleave l with e | rfl
    · rw [pre _ (M.lt_next_iff.mpr ((M.next _ _).mpr e)),step j e]
    · exact hd

private theorem hist_unique {f : N → N} {a k l c d : N}
    (hc : M.History f a k c) (hd : M.History f a l d) (i : N)
    (ik : i ≤ k) (il : i ≤ l) : M.atIndex c i = M.atIndex d i := by
  have test : Ad M (fun j => j ≤ k ∧ j ≤ l → M.atIndex c j = M.atIndex d j) :=
    ((M.idFn.le (M.K k)).and (M.idFn.le (M.K l))).imp
      (((M.K c).idx M.idFn).eq ((M.K d).idx M.idFn))
  refine M.ind test (fun _ => hc.1.trans hd.1.symm) ?_ i ⟨ik,il⟩
  rintro j ih ⟨jk,jl⟩
  have x := (M.next _ _).mp jk
  have y := (M.next _ _).mp jl
  rw [hc.2 j x,hd.2 j y,ih ⟨x.le,y.le⟩]

theorem iterate {f : N → N} (hf : Fn M f) (a : N) :
    ∃ g, Fn M g ∧ g 0 = a ∧ ∀ i, g (M.S i) = f (g i) := by
  choose c hc using M.hist_exists hf a
  let g := fun i => M.atIndex (c i) i
  refine ⟨g,?_,(hc 0).1,fun i => ?_⟩
  · apply M.graph
    intro u v hu hv
    change Fn M u at hu
    change Fn M v at hv
    apply Ad.of_eq (p := fun i => ∃ d, M.History f a (u i) d ∧ M.atIndex d (u i) = v i)
    · apply M.ex (p := fun i d => M.History f a (u i) d ∧ M.atIndex d (u i) = v i)
      intro j d hj hd
      exact (M.hist hf a (hu.comp hj) hd).and ((hd.idx (hu.comp hj)).eq (hv.comp hj))
    · intro i
      constructor
      · rintro ⟨d,b,w⟩
        exact (M.hist_unique (hc (u i)) b _ le_rfl le_rfl).trans w
      · exact fun w => ⟨_,hc (u i),w⟩
  · change M.atIndex _ _ = f (M.atIndex _ _)
    rw [(hc (M.S i)).2 i (M.lt_next i),
      M.hist_unique (hc (M.S i)) (hc i) i (M.lt_next i).le le_rfl]

theorem pick {r : N → N → Prop} (hr : Bin M r) (total : ∀ i, ∃ j, r i j) :
    ∃ f, Fn M f ∧ ∀ i, r i (f i) := by
  choose f hf using fun i => M.least (p := r i) (hr (M.K i) M.idFn) (total i)
  refine ⟨f,M.graph ?_,fun i => (hf i).1⟩
  intro u v hu hv
  change Fn M u at hu
  change Fn M v at hv
  apply Ad.of_eq (p := fun i => r (u i) (v i) ∧ ∀ j, r (u i) j → v i ≤ j)
  · refine (hr hu hv).and ?_
    apply M.all (p := fun i j => r (u i) j → v i ≤ j)
    intro w j hw hj
    exact (hr (hu.comp hw) hj).imp ((hv.comp hw).le hj)
  · intro i
    constructor
    · exact fun h => le_antisymm ((hf _).2 _ h.1) (h.2 _ (hf _).1)
    · intro e
      rw [← e]
      exact hf _

theorem orbit {p : N → Prop} {r : N → N → Prop} (hp : Ad M p) (hr : Bin M r)
    (live : ∀ i, p i → ∃ j, r i j ∧ p j) {a : N} (ha : p a) :
    ∃ g, Fn M g ∧ g 0 = a ∧ (∀ i, p (g i)) ∧ ∀ i, r (g i) (g (M.S i)) := by
  have step : Bin M (fun i j => p i → r i j ∧ p j) :=
    fun hi hj => (hp.subst hi).imp ((hr hi hj).and (hp.subst hj))
  obtain ⟨f,hf,ok⟩ := M.pick (r := fun i j => p i → r i j ∧ p j) step (fun i => by
    by_cases h : p i
    · obtain ⟨j,hj⟩ := live i h
      exact ⟨j,fun _ => hj⟩
    · exact ⟨i,fun k => (h k).elim⟩)
  obtain ⟨g,hg,init,run⟩ := M.iterate hf a
  have all := M.ind (hp.subst hg) (init.symm ▸ ha : p (g 0)) (fun i ih => by
    rw [run]
    exact (ok _ ih).2)
  refine ⟨g,hg,init,all,fun i => ?_⟩
  rw [run]
  exact (ok _ (all i)).1

end Model

def WO (M : Model N) (r : N → N → Prop) : Prop :=
  ¬ ∃ f, Fn M f ∧ ∀ i, r (f (M.S i)) (f i)

theorem TI.wo {r : N → N → Prop} (h : TI M r) : WO M r := by
  rintro ⟨f,hf,lt⟩
  have test : Ad M (fun x => ∃ i, f i = x) :=
    M.ex (p := fun x i => f i = x) (fun hx hi => (hf.comp hi).eq hx)
  have avoid := h _ test.neg (by
    rintro x pre ⟨i,rfl⟩
    exact pre _ (lt i) ⟨_,rfl⟩)
  exact avoid (f 0) ⟨_,rfl⟩

theorem WO.ti {r : N → N → Prop} (h : WO M r) (hr : Bin M r) : TI M r := by
  intro p hp prog a
  by_contra bad
  have live (i : N) (hi : ¬ p i) : ∃ j, r j i ∧ ¬ p j := by
    by_contra fail
    exact hi (prog i (fun j b => Classical.byContradiction (fun k => fail ⟨j,b,k⟩)))
  obtain ⟨g,hg,_,_,d⟩ := M.orbit hp.neg (r := fun i j => r j i)
    (fun hi hj => hr hj hi) live bad
  exact h ⟨g,hg,d⟩

end OneY.PairPTO.ACA.Geo

#print axioms OneY.PairPTO.ACA.Geo.Model.orbit
#print axioms OneY.PairPTO.ACA.Geo.WO.ti
