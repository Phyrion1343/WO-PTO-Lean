import OneY.PairPTO.Reflection

/-!
# Local consequences of finite reflection

A valid control always admits a column strictly before the cut. Every
strictly cheaper root can be returned to that same cut from arbitrarily
late positions below it. Only diagrams of size at most three are needed.
-/

namespace OneY.PairPTO.Pair

open OneY.RootIndexed

variable {r k : Nat} {X : Type} {lt : X → X → Prop}
    (W : Pair r lt) {t x b s h : X}

private def blank (n : Nat) : Diagram where
  size := n
  atoms := []
  valid := by simp

theorem earlier (ctrl : W.rel k t x b) : ∃ y, lt y x := by
  let f : Nat → X := fun _ => x
  have hf : Representation lt (fun _ => True) W.rel (blank 1) f := by
    refine ⟨fun _ _ => trivial, ?_, by simp [blank]⟩
    intro i j hij hj
    change j < 1 at hj
    omega
  obtain ⟨g,_,_,below,_⟩ := W.reflect (blank 1) 0 k t b f [] (Nat.zero_lt_succ _) hf
    trivial (fun _ _ => (W.shape ctrl).2.2) ctrl (by simp) (by simp) (by simp)
  exact ⟨g 0, below 0 (Nat.zero_lt_succ _)⟩

private theorem return_at (tr : ∀ {a b c}, lt a b → lt b c → lt a c)
    (ctrl : W.rel k t x b) (st : lt s t)
    {cut a d : Nat} {f : Nat → X} (ha : a < cut) (hd : d < cut)
    (root : f a = s) (fixed : f d = h) (endpt : f cut = x)
    (order : ∀ i j, i < j → j ≤ cut → lt (f i) (f j)) :
    ∃ y, lt h y ∧ lt y x ∧ W.rel k s y x := by
  have hf : Representation lt (fun _ => True) W.rel (blank (cut+1)) f :=
    ⟨fun _ _ => trivial, fun i j l hj => order i j l (Nat.le_of_lt_succ hj),by simp [blank]⟩
  have hx := (W.shape ctrl).2.2
  have below : Bounded lt (cut+1) f b := by
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
    · exact endpt.symm ▸ hx
    · have e := order i cut l (Nat.le_refl _)
      rw [endpt] at e
      exact tr e hx
  have ctrl' : W.rel k t (f cut) b := by rw [endpt]; exact ctrl
  let need : TopAtom := ⟨k,a,cut⟩
  have hv : need.Valid (cut+1) := ⟨Nat.le_of_lt ha, Nat.lt_succ_self _⟩
  have adm : Admissible lt k cut t f need := .inr ⟨rfl,ha,by change lt (f a) t; rw [root]; exact st⟩
  have holds : need.Holds W.rel f b := by
    change W.rel k (f a) (f cut) b
    rw [root]
    exact W.weaken st ctrl'
  obtain ⟨g,hg,freeze,under,holds'⟩ := W.reflect (blank (cut+1)) cut k t b f [need]
    (Nat.lt_succ_self _) hf trivial below ctrl' (by simpa [blank] using hv)
    (by simpa using adm) (by simpa using holds)
  have ord := hg.ordered d cut hd (Nat.lt_succ_self _)
  rw [freeze d hd,fixed] at ord
  have lo := under cut (Nat.lt_succ_self _)
  rw [endpt] at lo
  have out : W.rel k (g a) (g cut) (f cut) := holds' need List.mem_cons_self
  rw [freeze a ha,root,endpt] at out
  exact ⟨g cut,ord,lo,out⟩

theorem supply (tr : ∀ {a b c}, lt a b → lt b c → lt a c)
    (_irr : ∀ a, ¬lt a a) (tot : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (ctrl : W.rel k t x b) (st : lt s t) (hx : lt h x) :
    ∃ y, lt h y ∧ lt y x ∧ W.rel k s y x := by
  have sx : lt s x := by
    rcases (W.shape ctrl).2.1 with rfl|l
    · exact st
    · exact tr st l
  have triple : ∀ v w : X, lt v w → lt w x →
      ∀ i j, i < j → j ≤ 2 →
      lt (if i = 0 then v else if i = 1 then w else x)
         (if j = 0 then v else if j = 1 then w else x) := by
    intro v w vw wx i j ij hj
    have vx := tr vw wx
    (repeat' split) <;> first | assumption | omega
  rcases tot s h with l|e|l
  · exact W.return_at tr ctrl st (a := 0) (d := 1) (cut := 2)
      (f := fun i => if i = 0 then s else if i = 1 then h else x)
      (by decide) (by decide) rfl rfl rfl (triple s h l hx)
  · subst h
    refine W.return_at tr ctrl st (a := 0) (d := 0) (cut := 1)
      (f := fun i => if i = 0 then s else x)
      (by decide) (by decide) rfl rfl rfl ?_
    intro i j ij hj
    rw [show i = 0 by omega,show j = 1 by omega]
    exact sx
  · exact W.return_at tr ctrl st (a := 1) (d := 0) (cut := 2)
      (f := fun i => if i = 0 then h else if i = 1 then s else x)
      (by decide) (by decide) rfl rfl rfl (triple h s l sx)

end OneY.PairPTO.Pair
