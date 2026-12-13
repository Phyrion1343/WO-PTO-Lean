import OneYTruth.PairPTO.PrimrecSchedule
import OneY.PairPTO.SparseCode

/-!
# Primitive recursion for the sparse update

The arguments and the finite table can all depend on the same code.
Only pointwise primitive recursive lookup is required of the old table.
-/

namespace OneY.PairPTO.Sparse.Code

variable {α : Type} [Primcodable α]

theorem primrec_copy {M : α → Prices} {c u k p i x y : α → Nat}
    (hM : ∀ {v a b : α → Nat}, Primrec v → Primrec a → Primrec b →
      Primrec (fun z => M z (v z) (a z) (b z)))
    (hc : Primrec c) (hu : Primrec u) (hk : Primrec k) (hp : Primrec p)
    (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => Sparse.copy (M z) (c z) (u z) (k z) (p z) (i z) (x z) (y z)) := by
  have gap := Primrec.nat_sub.comp hu hc
  have early := Primrec.nat_lt.comp hx hc
  have shifted := Primrec.ite early hx (Primrec.nat_sub.comp hx gap)
  have val := hM hi shifted (Primrec.nat_sub.comp hy gap)
  have lift := Primrec.ite (Primrec.nat_le.comp val hc) val (Primrec.nat_add.comp val gap)
  have keep := Primrec.ite (early.or (Primrec.nat_le.comp hu hx)) lift (Primrec.const 0)
  have cap := Primrec.ite (Primrec.nat_lt.comp hi hk) hu
    (Primrec.ite (Primrec.eq.comp hi hk) hp (Primrec.const 0))
  have ret := Primrec.ite ((Primrec.eq.comp hy hu).and (Primrec.nat_lt.comp hx hu))
    (Primrec.nat_min.comp cap (hM hi hx hu)) (Primrec.const 0)
  exact Primrec.ite (Primrec.nat_lt.comp hy hu) (hM hi hx hy)
    (Primrec.nat_max.comp keep ret)

end OneY.PairPTO.Sparse.Code
