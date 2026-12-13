import OneYTruth.ACA.Certificate

/-! A number universal costs a bounded check at the current depth.
A number existential uses one track of the stream as a choice function
on coded assignments. Only standard truth is used to choose this track.
No choice principle on the nonstandard second-order domain is needed. -/
namespace OneY.PairPTO.ACA.Raw
open scoped Classical
variable {P : Pred}

theorem Certified.all (p : Certified P) :
    Certified (fun R e => ∀ t, P R (R.pair e t)) := by
  intro read h
  obtain ⟨B,b,⟨g,u⟩,t⟩ := p h
  have body := b.pre (PR.id.left.left.pair (PR.id.left.right.pair PR.id.right))
  refine ⟨_,body.allBound PR.id.left.len,⟨g,?_⟩,?_⟩
  · intro x e m y
    simp only [RawModel.standardModel.left_pair,RawModel.standardModel.right_pair]
    exact fun j _ => u x _ m (y j)
  · intro N l z W R a e r j
    apply t R a
    intro k
    obtain ⟨x,bx,m,y⟩ := r (max k (R.M.S j))
    simp only [R.left_pair,R.right_pair] at y
    exact ⟨x,(le_max_left _ _).trans bx,fun i l => m i (l.trans_le (le_max_left _ _)),
      y j ((R.M.next _ _).mp ((le_max_right _ _).trans bx))⟩

theorem Certified.ex (p : Certified P) :
    Certified (fun R e => ∃ t, P R (R.pair e t)) := by
  intro read h
  obtain ⟨B,b,⟨g,u⟩,t⟩ := p h.right
  have w := h.left.comp (PR.id.left.digit PR.id.right).right
  have body := b.pre (PR.id.left.pair (PR.id.right.pair w))
  have choose (e : Nat) : ∃ i, (∃ j, P RawModel.standardModel
      (RawModel.standardModel.pair e j)) →
      P RawModel.standardModel (RawModel.standardModel.pair e i) := by
    by_cases a : ∃ j, P RawModel.standardModel (RawModel.standardModel.pair e j)
    · obtain ⟨i,r⟩ := a
      exact ⟨i,fun _ => r⟩
    exact ⟨0,fun k => (a k).elim⟩
  choose d v using choose
  refine ⟨_,(PR.id.right.lt PR.id.left.len).imp body,
    ⟨fun i => RawModel.standardModel.pair (d i) (g i),?_⟩,?_⟩
  · intro x e m y
    simp only [RawModel.standardModel.left_pair,RawModel.standardModel.right_pair]
    intro j
    have a := (congrArg RawModel.standardModel.left (m e j)).trans
      (RawModel.standardModel.left_pair _ _)
    rw [a]
    exact u x _ (fun i l => (congrArg RawModel.standardModel.right (m i l)).trans
      (RawModel.standardModel.right_pair _ _)) (v e y)
  · intro N l z W R a e r
    refine ⟨R.left (a e),t R (fun i => R.right (a i)) _ ?_⟩
    intro k
    obtain ⟨x,bx,m,y⟩ := r (max k (R.M.S e))
    simp only [R.left_pair,R.right_pair] at y
    have he := R.M.lt_next e
    have j := he.trans_le (le_max_right k _)
    have v := y (j.trans_le bx)
    have eq : read R (R.right (digit R x e)) = a e := m e j
    rw [eq] at v
    exact ⟨x,(le_max_left _ _).trans bx,
      fun i l => congrArg R.right (m i (l.trans_le (le_max_left _ _))),v⟩

end OneY.PairPTO.ACA.Raw
#print axioms OneY.PairPTO.ACA.Raw.Certified.ex
#print axioms OneY.PairPTO.ACA.Raw.Certified.all
