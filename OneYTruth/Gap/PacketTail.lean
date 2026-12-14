import OneYTruth.Gap.PacketGrid

/-! A simultaneous bound for finite parameters. The last row remains
entirely available after the new start. The only exhaustiveness used
here is the literal height exhaustiveness of the thin theory. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {a b c d x y z s l i j f g t : U} {H : HeadData V} {k : ℕ} {N : Num V}

theorem packet_set (H : HeadData V) (P : Finset U) :
    ∃ s, ∀ a, Head.Trans V a → Mem V s a → ∀ x ∈ P, Mem V x a := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨H.omega,by simp⟩
  | @insert x t _ ih =>
    obtain ⟨s,q⟩ := ih
    obtain ⟨d,r⟩ := (HeadBackground.base H).double x s
    refine ⟨d,fun a tr m y h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl|l
    · exact tr _ m _ ((r _).mpr (.inl rfl))
    exact q _ tr (tr _ m _ ((r _).mpr (.inr rfl))) _ l

theorem Data.include_last (D : Data H k N) {J : Num V} (E : Data H k J)
    (h : Mem V i D.d) (l : Below V E.c (D.start i)) :
    Below V E.last (D.L (D.start i)) := by
  have m := (D.stage i h).2
  have o := PairLex.member_ord D.run.1 m
  have t := l.down H o E.run.1.1 D.run.1 m
  obtain ⟨v,w,r⟩ := E.run.2.2.2.2
  have f := D.unique ((Levels.History.coherent H E.run D.run (.inr rfl) (.inl t) _ _ _).mp r)
  rw [f]
  by_cases a : Mem V E.c (D.start i)
  · exact D.nested _ _ a (.inl m)
  rw [HeadClock.initial_eq H o E.run.1.1 l a]
  exact fun _ e => e

theorem tail (M : Universe Truth.checks k true V) (P : Finset U) :
    ∃ (N : Num V) (D : Data M.toHeadData k N) (i : U), Mem V i D.d ∧
     (∀ x ∈ P, Mem V x (D.L (D.start i))) ∧
     ∀ x y w, GridFormula.Word V (List.replicate k M.height) w →
          Graph.Pair V x N.val w → Graph.Entry V D.f x y → Mem V i y := by
  let H := M.toHeadData
  obtain ⟨s,r⟩ := packet_set H P
  obtain ⟨J,E,b,⟨pw,x,y,m,l,hx,hy,p,q,t⟩,h⟩ := covered M s
  have hm := finite_op H p (numeral H hx) ((H.numbers _).mp J.property)
  have hl := finite_op H q hm (numeral H hy)
  obtain ⟨n,mn,sn⟩ := H.least.1.2 _ hl
  let N : Num V := ⟨n,(H.numbers _).mpr mn⟩
  obtain ⟨D,d⟩ := all M N
  obtain ⟨i,mi,c,u⟩ := before_row D pw t ((sn _).mpr (.inr rfl))
  have inc := D.include_last E mi (fun z mz => d i mi _ (c z mz))
  exact ⟨N,D,i,mi,r _ (D.trans _ (.inl (D.stage _ mi).2)) (inc _ h),u⟩

#print axioms tail
end OmegaY.PTO.Gap.Thin.PacketTower
