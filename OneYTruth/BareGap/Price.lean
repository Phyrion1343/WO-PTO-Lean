import OneYTruth.BareGap.Compre

/-! Compare both possible polarities of any subformula with the enclosing price. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}

theorem query_lt {a b : Aux.Keys 0 (Dot (r+1) m)} {l k : Fin r}
    (h : Present w w.b a) (t : Present w w.b b)
    (v : (Mode.localAt k b).ok l a) (s t' : Fin (span D+1)) :
    (Grade.pin l (w.slot (a 0) s)).Before (.pin k (w.slot (b 0) t')) := by
  rcases v.2 with lt|⟨eq,i,_,le⟩
  · exact Or.inl lt
  have e : i = 0 := by omega
  subst i
  exact Or.inr ⟨eq,(w.across _ (h 0).1 _ (t 0).1 le _).trans_le
    ((w.first _ (t 0).1).symm.trans_le ((w.inside _ (t 0).1).monotone (Fin.zero_le _)))⟩

theorem private_lt (h : Present w w.b a) (ok : Ready w w.b v)
    (k : Fin (span D+1)) (l : 4*p.shape.depth+4 < k.val) (i : Fin r) (d : Bool) :
    (fee w d (label (.localAt i a) v p)).Before (.pin i (w.slot (a 0) k)) := by
  have u : tick d ≤ 1 := by cases d <;> decide
  have lt : index D p.shape.depth d < k := by
    change min (4*p.shape.depth+tick d+3) (span D) < k.val
    omega
  cases p with
  | imp | all => exact Or.inr ⟨rfl,w.inside _ (h 0).1 lt⟩
  | atom b =>
    cases b with
    | call j t y =>
      rw [label,evalAtom]
      split
      · next e => exact query_lt (ok.key t) h e _ _
      trivial
    | bot | mem => trivial
    | _ => simp only [label,evalAtom,Tag.bit]; split <;> trivial

theorem below_rate (h : M.present w w.b) (ok : Ready w w.b v)
    (l : p.shape.depth < n) (b : n ≤ D) (d : Bool) :
    (fee w d (label M v p)).Before (rate w true n M) := by
  cases M with
  | outer =>
    have a := public_lt w d v p
    have t : guard p < 4*n+tick true := by unfold guard; omega
    simp only [rate]
    cases eq : fee w d (label .outer v p) with
    | top j =>
      rw [eq] at a
      exact Nat.lt_trans a t
    | _ => trivial
  | localAt i a =>
    apply private_lt h.1 ok (index D n true)
    change _ < min (4*n+tick true+3) (span D)
    unfold span
    omega

end Kit

end OmegaY.PTO.Gap.Comp.Plane
