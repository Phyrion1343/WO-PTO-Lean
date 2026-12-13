import OneYTruth.PairPTO.Arithmetic
import OneYTruth.PairPTO.SparseLiftPR
import OneYTruth.PairPTO.Uniform
import OneY.PairPTO.SparseLeast

/-!
# Arithmetical comprehension and the reflection-pair scheme

All number quantifiers in the finite-history argument are interpreted
inside the same collection of reals. In particular WO quantifies only
over descending functions whose graphs belong to that collection.
-/
namespace OneY.PairPTO
open Sparse Sparse.Least Source.Code

theorem entry_pr : Primrec₂ entry := by
  let tail (n : Nat) := (Source.Schedule.split n).2
  have formula (n i : Nat) : entry n i = (Source.Schedule.split (tail^[i] n)).1 := by
    induction i generalizing n with
    | zero => rfl
    | succ i ih => rw [entry,Function.iterate_succ_apply]; exact ih _
  have it : Primrec (fun z : Nat × Nat => tail^[z.2] z.1) :=
    Primrec.nat_iterate Primrec.snd Primrec.fst
      (Primrec₂.mk (Primrec.snd.comp (primrec_split.comp Primrec.snd)))
  exact Primrec₂.mk ((Primrec.fst.comp (primrec_split.comp it)).of_eq
    (fun z => (formula z.1 z.2).symm))

namespace Ideal
variable {M : Ideal} {A : Type} [Primcodable A] {r : Nat} {X : Type} {L : X → X → Prop}

structure Data (M : Ideal) (W : Pair r L) (C : Numbering X) : Prop where
  norm : M.Fun (fun n => C.enc (C.dec n))
  cmp : M.Has (fun z : Nat × Nat => L (C.dec z.1) (C.dec z.2))
  rel : M.Has (fun z : Nat × Nat × Nat × Nat =>
    W.rel z.1 (C.dec z.2.1) (C.dec z.2.2.1) (C.dec z.2.2.2))

/-- The decoder may repeat a fixed default for invalid names. -/
def PairSentence (M : Ideal) (r : Nat) : Prop :=
  ∃ (X : Type) (L : X → X → Prop) (W : Pair r L) (C : Numbering X),
    (∀ x, ¬L x x) ∧ (∀ {x y z}, L x y → L y z → L x z) ∧
    (∀ x y, L x y ∨ x = y ∨ L y x) ∧ Data M W C ∧ M.WO (fun a b => L (C.dec a) (C.dec b))

theorem bounded {n : A → Nat} {P : A → Nat → Prop}
    (hn : Primrec n) (hp : M.Has (fun z : A × Nat => P z.1 z.2)) :
    M.Has (fun a => ∀ i : Fin (n a), P a i) := by
  apply Has.of_eq (P := fun a => ∀ i, i < n a → P a i)
  · exact M.all_nat (P := fun a i => i < n a → P a i)
      ((M.pr (Primrec.nat_lt.comp Primrec.snd (hn.comp Primrec.fst))).imp hp)
  · intro a
    exact ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩

namespace Data
variable {W : Pair r L} {C : Numbering X} (d : Data M W C)
    {t a b : A → Nat}

private theorem width (r : Nat) (ht : Primrec t) :
    Primrec (fun z => (stage r (t z)).width) :=
  Primrec.fst.comp ((Code.primrec_stage r).comp ht)

include d in
private theorem order (ht : Primrec t) (hb : Primrec b) :
    M.Has (fun z => ∀ x y : Fin (stage r (t z)).width, x.val < y.val →
      L (label C (b z) x) (label C (b z) y)) := by
  apply bounded (P := fun z x => ∀ y : Fin (stage r (t z)).width, x < y.val →
      L (label C (b z) x) (label C (b z) y)) (width r ht)
  apply bounded (P := fun z y => z.2 < y → L (label C (b z.1) z.2) (label C (b z.1) y))
    ((width r ht).comp Primrec.fst)
  have u : Primrec (fun z : (A × Nat) × Nat => b z.1.1) := hb.comp (Primrec.fst.comp Primrec.fst)
  have x : Primrec (fun z : (A × Nat) × Nat => z.1.2) := Primrec.snd.comp Primrec.fst
  exact (M.pr (Primrec.nat_lt.comp x Primrec.snd)).imp
    (d.cmp.comp ((entry_pr.comp u x).pair (entry_pr.comp u Primrec.snd)))

include d in
private theorem atom (ht : Primrec t) (hb : Primrec b) :
    M.Has (fun z => ∀ k : Fin r, ∀ p x y : Fin (stage r (t z)).width,
      x.val < y.val → p.val+1 ≤ (stage r (t z)).M k x y →
        W.rel k (label C (b z) p) (label C (b z) x) (label C (b z) y)) := by
  let w := fun z => (stage r (t z)).width
  let test := fun z k p x y => x < y →
    p+1 ≤ Code.price (Code.data (stage r (t z))) k x y →
      W.rel k (label C (b z) p) (label C (b z) x) (label C (b z) y)
  apply Has.of_eq (P := fun z => ∀ k : Fin r, ∀ p x y : Fin (w z), test z k p x y)
  · apply bounded (P := fun z k => ∀ p x y : Fin (w z), test z k p x y) (Primrec.const r)
    apply bounded (P := fun z p => ∀ x y : Fin (w z.1), test z.1 z.2 p x y)
      ((width r ht).comp Primrec.fst)
    apply bounded (P := fun z x => ∀ y : Fin (w z.1.1), test z.1.1 z.1.2 z.2 x y)
      ((width r ht).comp (Primrec.fst.comp Primrec.fst))
    apply bounded (P := fun z y => test z.1.1.1 z.1.1.2 z.1.2 z.2 y)
      ((width r ht).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    let B := (((A × Nat) × Nat) × Nat) × Nat
    have u : Primrec (fun z : B => z.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have k : Primrec (fun z : B => z.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have p : Primrec (fun z : B => z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have x : Primrec (fun z : B => z.1.2) := Primrec.snd.comp Primrec.fst
    have y : Primrec (fun z : B => z.2) := Primrec.snd
    have v := Code.primrec_price ((Code.primrec_stage r).comp (ht.comp u)) k x y
    have a := hb.comp u
    exact (M.pr (Primrec.nat_lt.comp x y)).imp
      ((M.pr (Primrec.nat_le.comp (Primrec.succ.comp p) v)).imp (d.rel.comp
        (k.pair ((entry_pr.comp a p).pair ((entry_pr.comp a x).pair (entry_pr.comp a y))))))
  · intro z
    constructor <;> intro h k p x y lt v <;> apply h k p x y lt
    · rwa [Code.price_data k.isLt lt y.isLt]
    · rwa [Code.price_data k.isLt lt y.isLt] at v

include d in
theorem good (ht : Primrec t) (hb : Primrec b) :
    M.Has (fun z => Good W C (t z) (b z)) :=
  (d.order ht hb).and (d.atom ht hb)


private def raw (r t b i : Nat) : Nat := entry b (Code.pos (Code.data (stage r t)) i)

private theorem raw_eq {i t b : Nat} (hi : i < (stage r t).width) :
    C.dec (raw r t b i) = image (r := r) C t b i := by
  rw [raw,Code.pos_data hi]
  rfl

private theorem raw_pr (r : Nat) {i : A → Nat} (ht : Primrec t) (hb : Primrec b)
    (hi : Primrec i) : Primrec (fun z => raw r (t z) (b z) (i z)) :=
  entry_pr.comp hb (Code.primrec_pos.comp ((Code.primrec_stage r).comp ht) hi)

include d in
private theorem same {i j : A → Nat} (hi : Primrec i) (hj : Primrec j) :
    M.Has (fun z => C.dec (i z) = C.dec (j z)) := by
  have l := d.norm.precomp hi
  have r' := d.norm.precomp hj
  unfold Fun at l r'
  apply Has.of_eq (P := fun z => ∃ y, C.enc (C.dec (i z)) = y ∧ C.enc (C.dec (j z)) = y)
  · apply M.ex_nat
    exact l.and r'
  intro z
  constructor
  · rintro ⟨u,h,g⟩
    have e := congrArg C.dec (h.trans g.symm)
    rwa [C.inv,C.inv] at e
  · intro e
    exact ⟨_,congrArg C.enc e,rfl⟩

include d in
theorem ext (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) :
    M.Has (fun z => Extends W C (t z) (a z) (b z)) := by
  apply Has.and (d.good (Primrec.succ.comp ht) hb)
  apply Has.of_eq (P := fun z => ∀ i : Fin (stage r (t z)).width,
    C.dec (raw r (t z+1) (b z) i) = C.dec (raw r (t z) (a z) i))
  · apply bounded (P := fun z i =>
      C.dec (raw r (t z+1) (b z) i) = C.dec (raw r (t z) (a z) i)) (width r ht)
    exact d.same
      (raw_pr r ((Primrec.succ.comp ht).comp Primrec.fst) (hb.comp Primrec.fst) Primrec.snd)
      (raw_pr r (ht.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)
  intro z
  apply forall_congr'
  intro i
  have hi := Nat.lt_of_lt_of_le i.isLt (width_mono (Nat.le_succ (t z)))
  rw [raw_eq hi,raw_eq i.isLt]

include d in
theorem first (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) :
    M.Has (fun z => First W C (t z) (a z) (b z)) :=
  (d.ext ht ha hb).and (bounded (P := fun z i => ¬ Extends W C (t z) (a z) i) hb
    (d.ext (ht.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd).not)

include d in
theorem history (ht : Primrec t) (hb : Primrec b) :
    M.Has (fun z => History W C (t z) (b z)) := by
  apply Has.and (M.pr (Primrec.eq.comp
    (entry_pr.comp hb (Primrec.const 0)) (Primrec.const (seed W C))))
  apply bounded (P := fun z i => First W C i (entry (b z) i) (entry (b z) (i+1))) ht
  exact d.first Primrec.snd (entry_pr.comp (hb.comp Primrec.fst) Primrec.snd)
    (entry_pr.comp (hb.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))


include d in
theorem map (tr : ∀ {x y z}, L x y → L y z → L x z) (hr : 0 < r) :
    M.Fun (fun i => C.enc (Least.embedding W C tr i)) := by
  apply Has.of_eq (P := fun z : Nat × Nat => ∃ H, accepts W C z.1 z.2 H)
  · refine M.ex_nat (A := Nat × Nat) (P := fun z H => accepts W C z.1 z.2 H) ?_
    have i : Primrec (fun z : (Nat × Nat) × Nat => z.1.1) := Primrec.fst.comp Primrec.fst
    have t := primrec_publicTime.comp i
    have value := raw_pr r t (entry_pr.comp Primrec.snd t) i
    apply Has.and (d.history t Primrec.snd)
    have norm : M.Has (fun z : Nat × Nat => C.enc (C.dec z.1) = z.2) := d.norm
    apply Has.of_eq (norm.comp (value.pair (Primrec.snd.comp Primrec.fst)))
    intro z
    dsimp only [result]
    rw [raw_eq (Code.born hr z.1.1)]
  · exact fun z => (graph W C tr hr z.1 z.2).symm

end Data

theorem code_data (M : Ideal) (hr : 0 < r) : Data M (Code.pair hr) natural := by
  refine ⟨M.prfun (Primrec.id : Primrec (fun n : Nat => n)),M.pr (Code.primrec_lt hr),?_⟩
  refine M.ex_nat (A := Nat × Nat × Nat × Nat)
    (P := fun z t => Code.edgeBy r z.1 z.2.1 z.2.2.1 z.2.2.2 t = true) ?_
  have e : Primrec (fun z : (Nat × Nat × Nat × Nat) × Nat =>
      Code.edgeBy r z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) :=
    Code.primrec_edgeBy r (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact M.pr (Primrec.eq.comp e (Primrec.const true))

theorem pair_iff (M : Ideal) (hr : 0 < r) :
    M.PairSentence r ↔ M.WO (Code.lt r) := by
  constructor
  · rintro ⟨X,L,W,C,_,tr,_,d,wo⟩ ⟨f,hf,h⟩
    apply wo
    refine ⟨_,(d.map tr hr).comp hf,?_⟩
    intro i
    simp only [C.inv]
    exact Least.embedding_lt W C tr hr (h i)
  · exact fun h => ⟨Nat,Code.lt r,Code.pair hr,natural,Code.irrefl hr,Code.trans hr,
      Code.total hr,M.code_data hr,h⟩

theorem pair_down {t : Nat} (hr : 0 < r) (le : r ≤ t) (h : M.PairSentence t) :
    M.PairSentence r := by
  apply (M.pair_iff hr).mpr
  rintro ⟨f,hf,hlt⟩
  exact (M.pair_iff (hr.trans_le le)).mp h
    ⟨_,hf.postcomp (Lift.primrec_embed r t),fun i => Lift.embed_lt hr le (hlt i)⟩

end Ideal
end OneY.PairPTO

#print axioms OneY.PairPTO.Ideal.Data.map
#print axioms OneY.PairPTO.Ideal.pair_iff
#print axioms OneY.PairPTO.Ideal.pair_down
