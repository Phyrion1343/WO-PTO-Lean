import OneYTruth.ACA.GuardKB
import OneYTruth.ACA.GeoChoice

/-!
# Kleene–Brouwer induction for internally pathless families

A progressive predicate with a counterexample has a counterexample at
every *least possible prefix* length. We choose these witnesses by number
choice in the model. Their prefixes agree by minimality, so their diagonal
is an admitted path. This argument does not require the family to contain
any of the proper prefixes of its nodes.
-/
namespace OneY.PairPTO.ACA.Geo.GuardKB

variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}
  {valid bad : N → Prop} {len : N → N} {digit : N → N → N}

private def Agree (digit : N → N → N) (x y k : N) : Prop :=
  ∀ i, i < k → digit x i = digit y i

private def Best (bad : N → Prop) (len : N → N) (digit : N → N → N) (k x : N) : Prop :=
  bad x ∧ k ≤ len x ∧ ∀ y, bad y → ∀ i, i < k → i < len y →
    Agree digit x y i → digit x i ≤ digit y i

section
variable (db : Ad M bad) (dl : Fn M len)
  (dd : ∀ {f g}, Fn M f → Fn M g → Fn M (fun i => digit (f i) (g i)))

include dd in
private theorem agree_ad {x y k : N → N} (dx : Fn M x) (dy : Fn M y) (dk : Fn M k) :
    Ad M (fun j => Agree digit (x j) (y j) (k j)) := by
  apply M.all (p := fun j i => i < k j → digit (x j) i = digit (y j) i)
  intro j i hj hi
  exact (hi.lt (dk.comp hj)).imp ((dd (dx.comp hj) hi).eq (dd (dy.comp hj) hi))

include db dl dd in
private theorem best_ad : Bin M (Best bad len digit) := by
  intro k x dk dx
  refine (db.subst dx).and ((dk.le (dl.comp dx)).and ?_)
  apply M.all (p := fun j y => bad y → ∀ i, i < k j → i < len y →
    Agree digit (x j) y i → digit (x j) i ≤ digit y i)
  intro j y dj dy
  refine (db.subst dy).imp ?_
  apply M.all (p := fun t i => i < k (j t) → i < len (y t) →
    Agree digit (x (j t)) (y t) i → digit (x (j t)) i ≤ digit (y t) i)
  intro t i dt di
  have a := (dx.comp dj).comp dt
  have b := dy.comp dt
  exact (di.lt ((dk.comp dj).comp dt)).imp ((di.lt (dl.comp b)).imp
    ((agree_ad dd a b di).imp ((dd a di).le (dd b di))))

include dd in
private theorem consistent {x y k l : N} (hx : Best bad len digit k x)
    (hy : Best bad len digit l y) (i : N) (ik : i < k) (il : i < l) :
    digit x i = digit y i := by
  by_contra e
  have test : Ad M (fun j => j < k ∧ j < l ∧ digit x j ≠ digit y j) :=
    (M.idFn.lt (M.K k)).and ((M.idFn.lt (M.K l)).and
      (((dd (M.K x) M.idFn).eq (dd (M.K y) M.idFn)).neg))
  obtain ⟨j,⟨jk,jl,ne⟩,minj⟩ := M.least test ⟨i,ik,il,e⟩
  have eq : Agree digit x y j := fun t tj => Classical.byContradiction fun u =>
    (not_le_of_gt tj) (minj t ⟨lt_trans tj jk,lt_trans tj jl,u⟩)
  exact ne (le_antisymm (hx.2.2 y hy.1 j jk (lt_of_lt_of_le jl hy.2.1) eq)
    (hy.2.2 x hx.1 j jl (lt_of_lt_of_le jk hx.2.1) (fun t tj => (eq t tj).symm)))

variable (active : ∀ x, bad x → valid x)
  (prev : ∀ z, bad z → ∃ y, Lt valid len digit y z ∧ bad y)

include db dl dd active prev in
private theorem longer {k x : N} (hx : Best bad len digit k x) :
    ∃ y, bad y ∧ k < len y ∧ Agree digit x y k := by
  rcases lt_or_eq_of_le hx.2.1 with l | e
  · exact ⟨x,hx.1,l,fun _ _ => rfl⟩
  -- Remove ties by taking the least code for this exact counterexample string.
  have test : Ad M (fun z => bad z ∧ len z = k ∧ Agree digit x z k) :=
    db.and ((dl.eq (M.K k)).and (agree_ad dd (M.K x) M.idFn (M.K k)))
  obtain ⟨z,⟨bz,lz,sz⟩,mz⟩ := M.least test ⟨x,hx.1,e.symm,fun _ _ => rfl⟩
  obtain ⟨y,lt,by'⟩ := prev z bz
  rcases lt with ⟨nv,_⟩ | ⟨_,_,⟨i,iy,iz,eq,lt⟩ | ⟨eq,tail⟩⟩
  · exact (nv (active y by')).elim
  · rw [lz] at iz
    have le := hx.2.2 y by' i iz iy
      (fun j ji => (sz j (lt_trans ji iz)).trans (eq j ji).symm)
    rw [sz i iz] at le
    exact (not_le_of_gt lt le).elim
  · rw [lz] at eq tail
    have sy : Agree digit x y k := fun i ik => (sz i ik).trans (eq i ik).symm
    rcases tail with ly | ⟨ly,yz⟩
    · exact ⟨y,by',ly,sy⟩
    · exact (not_le_of_gt yz (mz y ⟨by',ly,sy⟩)).elim

include db dl dd active prev in
private theorem next_best {k x : N} (hx : Best bad len digit k x) :
    ∃ z, Best bad len digit (M.S k) z := by
  let cand := fun y => bad y ∧ k < len y ∧ Agree digit x y k
  have dc : Ad M cand :=
    db.and (((M.K k).lt dl).and (agree_ad dd (M.K x) M.idFn (M.K k)))
  have test : Ad M (fun v => ∃ y, cand y ∧ digit y k = v) :=
    M.ex (p := fun v y => cand y ∧ digit y k = v)
      (fun dv dy => (dc.subst dy).and ((dd dy (M.K k)).eq dv))
  obtain ⟨a,ha⟩ := longer db dl dd active prev hx
  obtain ⟨v,⟨z,⟨bz,lz,sz⟩,vz⟩,mv⟩ := M.least test ⟨_,a,ha,rfl⟩
  refine ⟨z,bz,(M.next _ _).mpr lz,fun y hy i hi ly eq => ?_⟩
  rcases M.cleave hi with ik | rfl
  · rw [← sz i ik]
    exact hx.2.2 y hy i ik ly (fun j ji => (sz j (lt_trans ji ik)).trans (eq j ji))
  · rw [vz]
    exact mv _ ⟨y,⟨hy,ly,fun j ji => (sz j ji).trans (eq j ji)⟩,rfl⟩

end

theorem of_noPath (dv : Ad M valid) (dl : Fn M len)
    (dd : ∀ {f g}, Fn M f → Fn M g → Fn M (fun i => digit (f i) (g i)))
    (no : ¬∃ g, Fn M g ∧ ∀ k, ∃ x, valid x ∧ k ≤ len x ∧
      ∀ i, i < k → digit x i = g i) :
    TI M (Lt valid len digit) := by
  intro p dp prog a
  by_contra fail
  let b := fun x => ¬ p x
  have d : Ad M b := dp.neg
  have pred : ∀ z, b z → ∃ y, Lt valid len digit y z ∧ b y := by
    intro z hz
    by_contra none
    exact hz (prog z fun y lt => Classical.byContradiction fun hy => none ⟨y,lt,hy⟩)
  have act : ∀ x, b x → valid x := by
    intro x bx
    by_contra nv
    obtain ⟨z,⟨bz,vz⟩,mz⟩ := M.least (d.and dv.neg) ⟨x,bx,nv⟩
    obtain ⟨y,lt,by'⟩ := pred z bz
    rcases lt with ⟨vy,v | yz⟩ | ⟨_,v,_⟩
    · exact vz v
    · exact not_le_of_gt yz (mz y ⟨by',vy⟩)
    · exact vz v
  have best : Bin M (Best b len digit) := best_ad d dl dd
  have test : Ad M (fun k => ∃ x, Best b len digit k x) :=
    M.proj (p := Best b len digit) best
  have all := M.ind test ⟨a,fail,M.zero _,fun _ _ i l => (not_lt_of_ge (M.zero i) l).elim⟩
    (fun _ ⟨_,hx⟩ => next_best d dl dd act pred hx)
  obtain ⟨f,df,hf⟩ := M.pick (r := fun k x => Best b len digit (M.S k) x)
    (fun dk dx => best dk.succ dx) (fun k => all (M.S k))
  exact no ⟨_,dd df M.idFn,fun k => ⟨f k,act _ (hf k).1,
    (M.lt_next k).le.trans (hf k).2.1,fun i hi =>
      consistent dd (hf k) (hf i) i (lt_trans hi (M.lt_next k)) (M.lt_next i)⟩⟩

end OneY.PairPTO.ACA.Geo.GuardKB

#print axioms OneY.PairPTO.ACA.Geo.GuardKB.of_noPath

