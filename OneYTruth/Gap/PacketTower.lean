import OneYTruth.Gap.HistoryBudget
import OneYTruth.Gap.Thin
import OneYTruth.Gap.HistoryOrd

/-! What is used of one packet of the thin theory. All level objects
are from one history. Indices, clocks and grid addresses are internal. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct Levels

variable {U : Type} {V : ℕ → U → U → Prop}

structure Data (H : HeadData V) (k : ℕ) (N : Num V) where
  d : U
  f : U
  c : U
  g : U
  last : U
  L : U → U
  start : U → U
  startGraph : U
  startEntry : ∀ i, Mem V i d → ∀ y, Graph.Entry V startGraph i y ↔ start i = y
  grid : GridFormula.IsGrid V k N.val H.height d f
  run : Levels.History.Runs V c g last
  rows : ∀ i, Through V c i → ∃ v t, Levels.Row V g i (L i) v t
  head : L H.height = H.carrier
  trans : ∀ i, Through V c i → Head.Trans V (L i)
  nested : ∀ i j, Mem V i j → Through V c j → ∀ x, Mem V x (L i) → Mem V x (L j)
  stage : ∀ i, Mem V i d → Mem V H.height (start i) ∧ Mem V (start i) c
  inc : ∀ i j, Mem V i j → Mem V j d → Mem V (start i) (start j)
  lim : ∀ i, Mem V i d → ∀ u, Mem V u (start i) → ∃ v, Mem V u v ∧ Mem V v (start i)
  height : ∀ i, Mem V i d → Mem V H.height (L (start i))

namespace Data
variable {k : ℕ} {H : HeadData V} {N : Num V} (D : Data H k N)
  {i j a v t : U}

theorem unique (m : Levels.Row V D.g i a v t) : a = D.L i := by
  have e := D.run.2.2.2.1 _ _ _ _ m
  obtain ⟨_,_,q⟩ := D.rows _ e.1
  exact (e.2.1 _ _ _ q).1.symm

theorem truth (m : Through V D.c i) :
    ∃ v t, Levels.Row V D.g i (D.L i) v t ∧ Truth.RowTest V (D.L i) v t := by
  obtain ⟨v,t,p⟩ := D.rows _ m
  exact ⟨v,t,p,(D.run.2.2.2.1 _ _ _ _ p).2.2.1⟩

theorem defn (m : Through V D.c j) (h : Levels.Before V i j)
    (q : Truth.RowTest V (D.L i) v t) :
    Levels.Def V (Truth.tests V) (D.L j) (D.L i) v t := by
  obtain ⟨_,_,p⟩ := D.rows _ m
  obtain ⟨w,s,r,u⟩ := D.truth (.inl (m.down D.run.1 h.1))
  obtain ⟨rfl,rfl⟩ := Truth.row_unique H q u
  exact (D.run.2.2.2.1 _ _ _ _ p).2.2.2.2.2 _ h _ _ _ r

theorem step (m : Through V D.c j) (h : Levels.Before V i j) :
    Levels.History.Step V (D.L i) (D.L j) := by
  have l : Through V D.c i := .inl (m.down D.run.1 h.1)
  obtain ⟨_,_,_,q⟩ := D.truth l
  exact Levels.History.Step.of_def H (D.trans i l) q (D.defn m h q)

theorem successor (h : Mem V i D.d) {u} (m : Mem V u (D.start i)) :
    ∃ v, Mem V v (D.start i) ∧ Levels.Before V u v := by
  obtain ⟨w,r,q⟩ := D.lim i h _ m
  have o := PairLex.member_ord D.run.1 (D.stage _ h).2
  obtain ⟨v,hv,l,b⟩ := Canonical.minimum H (bel 3 0) (.mem _ _)
    (by simp [bel,OneY.PairPTO.ACA.Second.Formula.free])
    (Function.update (fun _ => D.start i) 3 u) (fun z => Mem V u z)
    (by intro z; simp [bel,OneY.PairPTO.ACA.Second.Formula.Real,Mem])
    (by simpa using (show ∃ z, Mem V z (D.start i) ∧ Mem V u z from ⟨w,q,r⟩))
  simp only [Function.update_of_ne (by decide : (1:ℕ) ≠ 3)] at hv b
  refine ⟨v,hv,l,fun z a => ?_⟩
  by_cases e : Mem V z u
  · exact .inl e
  exact .inr (HeadClock.compareIn H o (o.1 _ hv _ a) m e (b _ a (o.1 _ hv _ a)))

theorem contains (h : Mem V i D.d) : Mem V H.carrier (D.L (D.start i)) := by
  obtain ⟨ha,hc⟩ := D.stage i h
  obtain ⟨j,m,b⟩ := D.successor h ha
  have s := D.step (.inl (D.run.1.1 _ hc _ m)) b
  rw [D.head] at s
  exact D.nested _ _ m (.inl hc) _ (s.level H ((H.old _).mp H.shared))

end Data
end OmegaY.PTO.Gap.Thin.PacketTower
