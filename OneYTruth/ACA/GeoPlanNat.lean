import OneYTruth.ACA.GeoPlan
import OneYTruth.PairPTO.Primrec
import OneY.PairPTO.SparseLeast

/-!
# The effective sparse plan

Edges of a stage are read in physical coordinates. For a step that inserts
[c,u), a root of a retained edge need not itself be an old point. In this
case the lifted *maximal* root witnesses the required weakening.
-/

namespace OneY.PairPTO.ACA.Geo.Plan
open Sparse Sparse.Least
open Price (old)

private def active (r n : Nat) (M : Prices) (l p x y : Nat) : Prop :=
  l < r ∧ x < y ∧ y < n ∧ p + 1 ≤ M l x y

private def stages (r : Nat) : Plan Nat where
  width t := (stage r t).width
  pos t := Code.pos (Code.data (stage r t))
  edge t := active r (stage r t).width (stage r t).M

private theorem effective (r : Nat) : (stages r).Effective := by
  constructor
  · exact Primrec.fst.comp (Code.primrec_stage r)
  · exact Primrec₂.mk (Code.primrec_pos.comp ((Code.primrec_stage r).comp Primrec.fst) Primrec.snd)
  · let X := Nat × Nat × Nat × Nat × Nat
    have d : Primrec (fun z : X => Code.data (stage r z.1)) :=
      (Code.primrec_stage r).comp Primrec.fst
    have l : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
    have p : Primrec (fun z : X => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have x : Primrec (fun z : X => z.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have y : Primrec (fun z : X => z.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have h := (Primrec.nat_lt.comp l (Primrec.const r)).and
      ((Primrec.nat_lt.comp x y).and ((Primrec.nat_lt.comp y (Primrec.fst.comp d)).and
        (Primrec.nat_le.comp (Primrec.succ.comp p) (Code.primrec_price d l x y))))
    have e : (fun z : X => (stages r).edge z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) =
        (fun z : X => active r (stage r z.1).width (Code.price (Code.data (stage r z.1)))
          z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
      funext z
      apply propext
      constructor <;> rintro ⟨lr,xy,yn,v⟩ <;> refine ⟨lr,xy,yn,?_⟩
      · rwa [Code.price_data lr xy yn]
      · rwa [Code.price_data lr xy yn] at v
    rw [e]
    exact h

variable {r n l k θ c u i p x y : Nat} {M : Prices}

private def down (c u i : Nat) := if i < c then i else i - (u - c)

private theorem down_old (cu : c < u) (i : Nat) :
    Fixed c u (old c u i) ∧ down c u (old c u i) = i := by
  unfold Fixed down Price.old
  split
  · omega
  · split <;> omega

private theorem down_after (cu : c < u) (iu : ¬ i < u) : down c u i = i-(u-c) :=
  if_neg (by omega)

private theorem recover_old
    (valid : ∀ {l x y}, l < r → x < y → y < n → M l x y ≤ x+1)
    (cu : c < u) (lr : l < r) (xy : x < y) (yn : y < n + (u-c))
    (yu : ¬ y < u) (fixed : x < c ∨ u ≤ x)
    (kept : p+1 ≤ Price.liftPrice c u (M l (down c u x) (y-(u-c)))) :
    ∃ q, ¬ q < p ∧ q < n+(u-c) ∧ Fixed c u q ∧
      active r n M l (down c u q) (down c u x) (down c u y) := by
  have lt : down c u x < y-(u-c) := by unfold down; split <;> omega
  have yn' : y-(u-c) < n := by omega
  have pos : 0 < M l (down c u x) (y-(u-c)) := by
    unfold Price.liftPrice at kept
    split at kept <;> omega
  obtain ⟨q,val⟩ : ∃ q, M l (down c u x) (y-(u-c)) = q+1 :=
    ⟨M l (down c u x) (y-(u-c)) - 1, by omega⟩
  have bound := valid lr lt yn'
  have qn : q < n := by omega
  rw [val,Price.liftPrice_succ] at kept
  refine ⟨old c u q,by omega, Price.old_lt qn, (down_old cu q).1,?_⟩
  rw [(down_old cu q).2,down_after cu yu]
  exact ⟨lr,lt,yn',val.ge⟩

private theorem recover
    (valid : ∀ {l x y}, l < r → x < y → y < n → M l x y ≤ x+1)
    (cu : c < u) (un : u < n)
    (e : active r (n+(u-c)) (Sparse.copy M c u k θ) l p x y)
    (yu : ¬ y < u) :
    (Fixed c u x ∧ ∃ q, ¬ q < p ∧ q < n+(u-c) ∧ Fixed c u q ∧
      active r n M l (down c u q) (down c u x) (down c u y)) ∨
    (y = u ∧ x < u ∧ down c u u = c ∧ active r n M l p x u ∧
      (l < k ∨ (l = k ∧ p < θ))) := by
  obtain ⟨lr,xy,yn,edge⟩ := e
  rw [Sparse.copy,if_neg yu] at edge
  have maxSplit {a b j : Nat} (h : j ≤ max a b) : j ≤ a ∨ j ≤ b := by omega
  rcases maxSplit edge with kept | tmpl
  · split at kept
    · next f =>
      exact Or.inl ⟨f.imp id Nat.not_lt.mpr, recover_old valid cu lr xy yn yu f kept⟩
    · omega
  · split at tmpl
    · next ret =>
      obtain ⟨eq,xu⟩ := ret
      obtain ⟨allowed,v⟩ := Nat.le_min.mp tmpl
      refine Or.inr ⟨eq,xu,?_,⟨lr,xu,un,v⟩,?_⟩
      · rw [down_after cu (Nat.lt_irrefl _)]
        omega
      · split at allowed
        · exact Or.inl (by assumption)
        · split at allowed <;> omega
    · omega

private theorem fire {t : Nat} (a : Source.Request) (ha : Source.schedule t = a)
    (e : (stage r t).Edge a.k a.p a.c a.u) :
    ∃ c u θ k d, (stages r).Fire Nat.succ entry t c u θ k d := by
  let B := stage r t
  let c := B.pos a.c
  let u := B.pos a.u
  let m := B.width + (u - c)
  have cu : c < u := e.2.2.1.2.2
  have un : u < B.width := B.slot e.2.2.1.2.1
  have ci : c < m := by unfold m; omega
  have ui : u < m := by unfold m; omega
  have nex : stage r t.succ = B.fire a e := stage_fire ha e
  have wid : (stages r).width t.succ = m := by
    change (stage r t.succ).width = _
    rw [nex]
    rfl
  let d := pack (down c u) m
  have get {j : Nat} (h : j < m) : entry d j = down c u j := entry_pack _ h
  refine ⟨c,u,B.pos a.p,a.k,d,cu,un,⟨e.1,cu,un,e.2.2.2⟩,?_,?_,?_,?_,?_,?_⟩
  · intro i ic
    rw [get (ic.trans ci), down, if_pos ic]
  · intro i iu im
    rw [wid] at im
    rw [get im,down_after cu iu]
    change ¬ i-(u-c) < c ∧ i-(u-c) < B.width
    unfold m at im
    omega
  · intro i j iu ij jm
    rw [wid] at jm
    rw [get (ij.trans jm),get jm,down_after cu iu,down_after cu (by omega : ¬ j < u)]
    omega
  · intro i hin
    change i < B.width at hin
    have him : i < (stage r t.succ).width := by rw [nex]; exact Nat.lt_of_lt_of_le hin (Nat.le_add_right _ _)
    change Fixed c u (Code.pos (Code.data (stage r t.succ)) i) ∧
      entry d (Code.pos (Code.data (stage r t.succ)) i) = Code.pos (Code.data B) i
    rw [Code.pos_data him,Code.pos_data hin,nex,B.pos_old a e hin]
    rw [get (show old c u (B.pos i) < m from Price.old_lt (B.slot hin))]
    exact down_old cu _
  · intro l p x y edge yu
    change active r (stage r t.succ).width (stage r t.succ).M l p x y at edge
    rw [nex] at edge
    obtain ⟨lr,xy,_,v⟩ := edge
    change p+1 ≤ Sparse.copy B.M c u a.k (B.pos a.p) l x y at v
    rw [Sparse.copy,if_pos yu] at v
    exact ⟨lr,xy,yu.trans un,v⟩
  · intro l p x y edge yu
    change active r (stage r t.succ).width (stage r t.succ).M l p x y at edge
    rw [nex] at edge
    have ym : y < m := edge.2.2.1
    rw [wid,get ym,get (edge.2.1.trans ym),get ui]
    rcases recover (M := B.M) (k := a.k) (θ := B.pos a.p) B.valid cu un edge yu with
      ⟨f,q,qp,qm,fq,v⟩ | template
    · refine Or.inl ⟨f,q,qp,qm,fq,?_⟩
      rwa [get qm]
    · exact Or.inr template

theorem canonical {r : Nat} (hr : 0 < r) :
    ∃ A : Plan Nat, A.Effective ∧ A.Valid Nat.succ entry (Code.lt r) (fun k => k < r) := by
  refine ⟨stages r,effective r,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · rintro t l p x y ⟨lr,xy,yn,v⟩
    have bound := (stage r t).valid lr xy yn
    exact ⟨lr,by omega,xy,yn⟩
  · exact fun i => ⟨_, Code.born hr i⟩
  · exact fun _ _ h => Nat.not_lt.mpr (Sparse.width_mono (Nat.not_lt.mp h))
  · intro t i h
    change i < (stage r t).width at h
    change Code.pos (Code.data (stage r t)) i < _
    rw [Code.pos_data h]
    exact (stage r t).slot h
  · intro t i j hi hj ij
    change i < (stage r t).width at hi
    change j < (stage r t).width at hj
    change Code.pos (Code.data (stage r t)) i < Code.pos (Code.data (stage r t)) j
    rw [Code.pos_data hi, Code.pos_data hj]
    exact (Sparse.lt_at (x := Code.point hr i) (y := Code.point hr j)
      (t := t) hi hj ((Code.lt_iff hr i j).mp ij)).2.2
  · intro t
    let a := Source.schedule t
    by_cases e : (stage r t).Edge a.k a.p a.c a.u
    · exact Or.inr (fire a rfl e)
    · have eq : stage r t.succ = stage r t := by
        rw [stage_succ,Stage.next,dif_neg e]
      left
      simp only [stages,eq]
      exact ⟨trivial,fun _ _ => trivial,fun _ _ _ _ h => h⟩

end OneY.PairPTO.ACA.Geo.Plan
#print axioms OneY.PairPTO.ACA.Geo.Plan.canonical

