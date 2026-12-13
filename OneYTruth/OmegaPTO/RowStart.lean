import OneYTruth.OmegaPTO.RowFields

/-! Initial physical tracks of the native seed layout. -/
namespace OmegaY.PTO.Public.Layout
open Geometry Geometry.Frame Table.Ledger
variable {F : Frame} {K r n : Nat} (L : Layout F K r n)

theorem uses_initial {a : Fin F.width} {i : Nat} (u : L.S.ledger.Uses i a) : a = L.S.C i := by
  rcases u with ⟨_,e|⟨_,_,_,_,_,_,rfl,rfl⟩⟩
  · exact e
  · rfl

theorem tracks (x : Nat) (h : x < n) : Nonempty (Tracks L.S.ledger L.t x) := by
  have all (i : Nat) := Technical.exists_row L.supply.normal (L.S.C i)
  choose gear g using all
  have pos (i) (hn : i < n) : L.v < L.S.C i ∧ L.S.C i < L.t := by
    obtain ⟨a,b,c,d,e⟩ := L.order hn
    exact ⟨a,b.trans (c.trans (d.trans e))⟩
  refine ⟨⟨L.positive,discipline_start _,h,(fun a => L.v < a ∧ a < L.t),gear,
    fun {i} _ => g i,fun {_} f => (L.all _ f.1).2.1,fun {_ _} f _ l => (L.pair f.1.le l).2,
    fun {i _} _ _ l => L.supply.paths l (g i).last.occurs (Nat.zero_le _),
    fun {_} f => L.supply.first_path f.2,?_,?_,?_⟩⟩
  · intro i le
    obtain ⟨a,b⟩ := pos _ (le.trans_lt h)
    exact (L.pair a.le b).2
  · intro i a f
    rw [L.uses_initial f]
    exact pos _ f.1
  · intro i a f
    rw [L.uses_initial f]
    obtain ⟨v,c,b,u,e⟩ := L.order f.1
    have vf := v.trans c
    refine ⟨_,_,_,L.bundle f.1 ((g i).peak L.supply.normal.toOrdered),
      ⟨vf,b.trans (u.trans e)⟩,⟨vf.trans b,u.trans e⟩,⟨(vf.trans b).trans u,e⟩,?_⟩
    intro j z zj lt
    rw [L.uses_initial zj] at lt ⊢
    exact L.separated (by
      rw [Fin.lt_def,L.point f.1,L.point zj.1] at lt
      omega) zj.1

end OmegaY.PTO.Public.Layout
#print axioms OmegaY.PTO.Public.Layout.tracks

