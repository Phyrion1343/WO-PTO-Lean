import OneYTruth.PairPTO.KB
import Mathlib.Computability.Primrec.List

/-!
# Exact primitive-recursive coding of the sum of Kleene–Brouwer orders

Each summand has a distinguished root. These supply a copy of ℕ that
permits us to absorb all invalid codes by a primitive-recursive bijection,
without adding any points to the order.
-/

namespace OneY.PairPTO.KB

private abbrev State := List Nat × Option Bool

/-- Scan the first list, retaining the unexamined second list until a
comparison is decided. The decision then stays fixed. -/
private def tick (t : State) (i : Nat) : State :=
  if t.2 = none then
    if t.1 = [] then ([], some true)
    else if i = t.1.getD 0 0 then (t.1.tail, none)
    else ([], some (decide (i < t.1.getD 0 0)))
  else t

private theorem frozen (p : List Nat) (b : Bool) :
    p.foldl tick ([], some b) = ([], some b) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem compare_iff (p q : List Nat) :
    (p.foldl tick (q, none)).2 = some true ↔ Before p q := by
  induction p generalizing q with
  | nil => simp [Before]
  | cons i p ih =>
    cases q with
    | nil => simp [Before,tick,frozen]
    | cons j q =>
      by_cases eq : i = j
      · subst j
        simpa [tick,List.getD,Before] using ih q
      · simp [tick,List.getD,Before,eq,frozen]

private theorem primrec_tick : Primrec₂ tick := by
  have x : Primrec (fun z : State × Nat => z.1.1) := Primrec.fst.comp Primrec.fst
  have y : Primrec (fun z : State × Nat => z.1.2) := Primrec.snd.comp Primrec.fst
  have hd := (Primrec.list_getD 0).comp x (Primrec.const 0)
  apply Primrec₂.mk
  unfold tick
  exact Primrec.ite (Primrec.eq.comp y (Primrec.const none))
    (Primrec.ite (Primrec.eq.comp x (Primrec.const [])) (Primrec.const ([], some true))
      (Primrec.ite (Primrec.eq.comp Primrec.snd hd)
        ((Primrec.list_tail.comp x).pair (Primrec.const none))
        ((Primrec.const []).pair (Primrec.option_some.comp
          (Primrec.nat_lt.comp Primrec.snd hd).decide)))) Primrec.fst

theorem primrec_Before : PrimrecRel Before := by
  have fold : Primrec (fun z : List Nat × List Nat => z.1.foldl tick (z.2, none)) :=
    Primrec.list_foldl (h := fun _ p => tick p.1 p.2) Primrec.fst
      (Primrec.snd.pair (Primrec.const none))
      (Primrec₂.mk (primrec_tick.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.eq.comp (Primrec.snd.comp fold) (Primrec.const (some true))).of_eq
    (fun z => compare_iff z.1 z.2)

namespace Code
open Encodable
open scoped Classical

abbrev Data := Nat × List Nat

def raw (a : Nat) : Data := (decode (α := Data) a).getD (0,[])

@[simp] theorem raw_encode (p : Data) : raw (encode p) = p := by
  simp only [raw, encodek, Option.getD_some]

variable (v : Data → Prop)

def hit (a : Nat) : Prop := encode (raw a) = a ∧ (raw a).2 ≠ [] ∧ v (raw a)

theorem hit_encode (p : Data) : hit v (encode p) ↔ p.2 ≠ [] ∧ v p := by
  simp [hit]

/-- At index a, reserve slot 0 for the encoded nonempty path if valid.
Use all remaining slots for roots in their original order. -/
noncomputable def unpack (n : Nat) : Data :=
  let a := n.unpair.1
  let k := n.unpair.2
  if hit v a then
    if k = 0 then raw a else (Nat.pair a (k-1), [])
  else (n, [])

noncomputable def pack (p : Data) : Nat :=
  if p.2 = [] then
    let a := p.1.unpair.1
    let k := p.1.unpair.2
    if hit v a then Nat.pair a (k+1) else p.1
  else Nat.pair (encode p) 0

theorem valid_unpack (roots : ∀ n, v (n, [])) (n : Nat) : v (unpack v n) := by
  unfold unpack
  dsimp only
  split
  · rename_i h
    split
    · exact h.2.2
    · exact roots _
  · exact roots _

theorem pack_unpack (n : Nat) : pack v (unpack v n) = n := by
  obtain ⟨a,k,e⟩ : ∃ a k, Nat.pair a k = n := ⟨_, _, Nat.pair_unpair n⟩
  subst n
  by_cases h : hit v a
  · cases k with
    | zero => simp [unpack,pack,h,h.2.1,h.1]
    | succ k => simp [unpack,pack,h]
  · simp [unpack,pack,h]

theorem unpack_pack (p : Data) (hp : v p) : unpack v (pack v p) = p := by
  rcases p with ⟨n, p⟩
  by_cases l : p = []
  · subst p
    by_cases h : hit v n.unpair.1 <;> simp [pack,unpack,h]
  · have h := (hit_encode v (n,p)).mpr ⟨l, hp⟩
    simp only [unpack,pack,l,if_false,Nat.unpair_pair,h,if_true,raw_encode]

def Earlier (p q : Data) := p.1 < q.1 ∨ p.1 = q.1 ∧ Before p.2 q.2

theorem primrec_Earlier : PrimrecRel Earlier := by
  have l : Primrec (fun z : Data × Data => z.1.1) := Primrec.fst.comp Primrec.fst
  have r : Primrec (fun z : Data × Data => z.2.1) := Primrec.fst.comp Primrec.snd
  exact (Primrec.nat_lt.comp l r).or ((Primrec.eq.comp l r).and
    (primrec_Before.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

end Code


namespace Code
open Encodable
open scoped Classical

theorem primrec_raw : Primrec raw :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const (0, []))

variable {A : Type} [Primcodable A] {v : A → Data → Prop}
  (hv : PrimrecRel v)

include hv

theorem primrec_hit {a : A → Nat} (ha : Primrec a) :
    PrimrecPred (fun z => hit (v z) (a z)) := by
  have h := primrec_raw.comp ha
  exact (Primrec.eq.comp (Primrec.encode.comp h) ha).and
    ((Primrec.eq.comp (Primrec.snd.comp h) (Primrec.const [])).not.and (hv.comp Primrec.id h))

theorem primrec_unpack {n : A → Nat} (hn : Primrec n) :
    Primrec (fun z => unpack (v z) (n z)) := by
  have a := Primrec.fst.comp (Primrec.unpair.comp hn)
  have k := Primrec.snd.comp (Primrec.unpair.comp hn)
  unfold unpack
  exact Primrec.ite (primrec_hit hv a)
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 0)) (primrec_raw.comp a)
      ((Primrec₂.natPair.comp a (Primrec.nat_sub.comp k (Primrec.const 1))).pair
        (Primrec.const []))) (hn.pair (Primrec.const []))

theorem primrec_pack {p : A → Data} (hp : Primrec p) :
    Primrec (fun z => pack (v z) (p z)) := by
  have width := Primrec.fst.comp hp
  have a := Primrec.fst.comp (Primrec.unpair.comp width)
  have k := Primrec.snd.comp (Primrec.unpair.comp width)
  unfold pack
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hp) (Primrec.const []))
    (Primrec.ite (primrec_hit hv a) (Primrec₂.natPair.comp a (Primrec.succ.comp k)) width)
    (Primrec₂.natPair.comp (Primrec.encode.comp hp) (Primrec.const 0))

end Code

namespace Branching

open Code

variable {X : Type} {R : X → X → Prop} (B : Branching R) (start : Nat → X)

def legal (z : Data) : Prop := B.valid (start z.1) z.2

noncomputable def read (i : Nat) : Data := unpack (B.legal start) i

theorem legal_read (i : Nat) : B.legal start (B.read start i) :=
  valid_unpack (B.legal start) (fun n => B.valid_nil (start n)) i

theorem read_injective : Function.Injective (B.read start) :=
  Function.LeftInverse.injective (pack_unpack (B.legal start))

noncomputable def write (n : Nat) (p : B.Node (start n)) : Nat :=
  pack (B.legal start) (n, p.val)

@[simp] theorem read_write (n : Nat) (p : B.Node (start n)) :
    B.read start (B.write start n p) = (n, p.val) :=
  unpack_pack (B.legal start) (n,p.val) p.property

/-- Comparison on all natural codes. -/
def lt (i j : Nat) : Prop := Earlier (B.read start i) (B.read start j)

@[simp] theorem lt_write (n : Nat) (p q : B.Node (start n)) :
    B.lt start (B.write start n p) (B.write start n q) ↔ B.before (start n) p q := by
  simp [lt, Earlier, before]

theorem primrec_lt (h : PrimrecPred (B.legal start)) : PrimrecRel (B.lt start) := by
  have hh : PrimrecRel (fun _ : Nat × Nat => B.legal start) := h.comp Primrec.snd
  exact primrec_Earlier.comp (primrec_unpack hh Primrec.fst) (primrec_unpack hh Primrec.snd)

theorem uniform_lt {r : Nat → X → X → Prop} (b : ∀ s, Branching (r s))
    (h : PrimrecPred (fun z : Nat × Nat × List Nat => (b z.1).legal start z.2)) :
    PrimrecPred (fun z : Nat × Nat × Nat => (b z.1).lt start z.2.1 z.2.2) := by
  have hh : PrimrecRel (fun z : Nat × Nat × Nat => (b z.1).legal start) :=
    h.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact primrec_Earlier.comp (primrec_unpack hh (Primrec.fst.comp Primrec.snd))
    (primrec_unpack hh (Primrec.snd.comp Primrec.snd))

end Branching

#print axioms Branching.uniform_lt

end OneY.PairPTO.KB
