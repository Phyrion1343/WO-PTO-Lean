import OneY.PairPTO.Score
import Mathlib.Computability.Primrec.List

/-! Primitive recursion for every branch of the geometric score update. -/
namespace OneY.PairPTO.Scripts

variable {α : Type} [Primcodable α]

theorem primrec_copy {D : α → Score} {c u k j i x y : α → Nat}
    (hD : ∀ {a b : α → Nat}, Primrec a → Primrec b → Primrec (fun z => D z (a z) (b z)))
    (hc : Primrec c) (hu : Primrec u) (hk : Primrec k) (hj : Primrec j)
    (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => Score.copy (D z) (c z) (u z) (k z) (j z) (i z) (x z) (y z)) := by
  have gap := Primrec.nat_sub.comp hu hc
  have a := Primrec.nat_sub.comp hx gap
  have b := Primrec.nat_sub.comp hy gap
  have lo := Primrec.nat_lt.comp hi hk
  have top := hD hc hc
  have lift := Primrec.nat_sub.comp (hD hu hu) top
  have update {v : α → Nat} (hv : Primrec v) :
      Primrec (fun z => Score.updated (D z) (c z) (u z) (k z) (i z) (v z)
        (y z - (u z - c z))) := by
    have vv := hD hv b
    have br := lo.and ((Primrec.nat_le.comp hc hv).and (Primrec.nat_le.comp top (hD hc hv)))
    exact Primrec.ite (br.and (Primrec.nat_le.comp top vv)) (Primrec.nat_add.comp vv lift) vv
  have cap := Primrec.ite lo (hD hu hu) (Primrec.ite (Primrec.eq.comp hi hk) hj (Primrec.const 0))
  have seam := Primrec.nat_min.comp (Primrec.nat_min.comp cap (hD hx hu)) (update hc)
  exact Primrec.ite (Primrec.nat_lt.comp hy hu) (hD hx hy)
    (Primrec.ite (Primrec.nat_lt.comp hx hc) (hD hx b)
      (Primrec.ite (Primrec.nat_lt.comp hx hu) seam (update a)))

end OneY.PairPTO.Scripts
