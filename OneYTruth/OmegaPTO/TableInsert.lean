import OneYTruth.OmegaPTO.TableCode

/-!
# The two actual insertions of a complete package

First cut at A(c), then at B(c). The first old A(c) is B(u)
in the intermediate table, which makes the second cut end there.
All old coordinates are moved twice. The complete left copies are
retained in their original numerical positions.
-/
namespace OmegaY.PTO.Pack

variable {K x y m n c u : Nat} {q : Keys.Key K Nat}

def move (p : Pack) (c u : Nat) : Nat → Nat :=
  old (p.B c) (p.B u) ∘ old (p.A c) (p.B u)

def splice (p : Pack) (c u : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  if x < u then f x else p.move c u (f (x-(u-c)))

theorem move_strict (p : Pack) (c u) : StrictMono (p.move c u) :=
  (old_strict _ _).comp (old_strict _ _)

theorem move_fix (p : Pack) (l : x < p.B c) : p.move c u x = x := by
  rw [move,Function.comp_apply,old_lt (l.trans (p.ba c)),old_lt l]

theorem move_cut (p : Pack) (cu : c < u) : p.move c u (p.B c) = p.B u := by
  rw [move,Function.comp_apply,old_lt (p.ba _),old_cut (p.strict cu)]

theorem splice_old (p : Pack) (cu : c < u) (f : Nat → Nat) (bound : ∀ x, f x ≤ p.A x)
    (x : Nat) : p.splice c u f (old c u x) = p.move c u (f x) := by
  unfold splice
  by_cases l : x < c
  · rw [old_lt l,if_pos (l.trans cu),p.move_fix ((bound x).trans_lt (p.sep l))]
  rw [old_ge (le_of_not_gt l),if_neg (by omega : ¬ x+(u-c) < u),Nat.add_sub_cancel]

theorem old_or_fresh (cu : c < u) {x : Nat} :
    x < u ∨ ∃ z, c ≤ z ∧ x = old c u z := by
  by_cases l : x < u
  · exact .inl l
  have le : c ≤ x-(u-c) := by omega
  exact .inr ⟨_,le,by rw [old_ge le]; omega⟩

theorem splice_lt (p : Pack) (cu : c < u) {f g : Nat → Nat} (x : Nat)
    (h : ∀ y, f y < g y) (b : ∀ y, g y ≤ p.A y) :
    p.splice c u f x < p.splice c u g x := by
  rcases old_or_fresh cu (x:=x) with l|⟨y,_,rfl⟩
  · rw [splice,splice,if_pos l,if_pos l]
    exact h _
  · rw [p.splice_old cu f (fun z => (h z).le.trans (b z)),p.splice_old cu g b]
    exact p.move_strict _ _ (h y)

def insert (p : Pack) (cu : c < u) : Pack where
  B := p.splice c u p.B
  P := p.splice c u p.P
  A := p.splice c u p.A
  pos := by
    intro x
    rcases old_or_fresh cu (x:=x) with l|⟨y,_,rfl⟩
    · rw [splice,if_pos l]
      exact p.pos x
    rw [p.splice_old cu _ (fun z => (p.ba z).le)]
    exact (p.move_fix (u:=u) (p.pos c)).ge.trans_lt (p.move_strict _ _ (p.pos y))
  bp := fun x => p.splice_lt cu x p.bp (fun z => (p.pa z).le)
  pa := fun x => p.splice_lt cu x p.pa (fun _ => le_rfl)
  sep := by
    intro x y xy
    rcases old_or_fresh cu (x:=y) with l|⟨v,cv,rfl⟩
    · rw [splice,splice,if_pos l,if_pos (xy.trans l)]
      exact p.sep xy
    rw [p.splice_old cu _ (fun z => (p.ba z).le)]
    rcases old_or_fresh cu (x:=x) with l|⟨w,_,rfl⟩
    · rw [splice,if_pos l]
      have e := p.sep l
      rw [← p.move_cut cu] at e
      exact e.trans_le ((p.move_strict _ _).monotone (p.strict.monotone cv))
    · rw [p.splice_old cu _ (fun _ => le_rfl)]
      exact p.move_strict _ _ (p.sep ((old_strict c u).lt_iff_lt.mp xy))

variable (p : Pack) (cu : c < u)

theorem oldB (y : Nat) : (p.insert cu).B (old c u y) = p.move c u (p.B y) :=
  p.splice_old cu _ (fun z => (p.ba z).le) _
theorem oldP (y : Nat) : (p.insert cu).P (old c u y) = p.move c u (p.P y) :=
  p.splice_old cu _ (fun z => (p.pa z).le) _
theorem oldA (y : Nat) : (p.insert cu).A (old c u y) = p.move c u (p.A y) :=
  p.splice_old cu _ (fun _ => le_rfl) _
theorem newB (l : y < u) : (p.insert cu).B y = p.B y := if_pos l
theorem newP (l : y < u) : (p.insert cu).P y = p.P y := if_pos l
theorem newA (l : y < u) : (p.insert cu).A y = p.A y := if_pos l

theorem old_code (h : Fits q x) : (p.insert cu).code (mapKey (old c u) q) =
    Word.shift (p.B c) (p.B u) (Word.shift (p.A c) (p.B u) (p.code q)) :=
  p.code_map _ _ (p.move c u) h (p.move_fix (p.pos c))
    (fun z _ => p.oldB cu z) (fun z _ => p.oldP cu z)

theorem new_code (h : Fits q x) (l : x < u) : (p.insert cu).code q = p.code q := by
  have e : mapKey id q = q := by
    funext a
    cases g : q a <;> simp [mapKey,g]
  have v := p.code_map (p.insert cu) id id h rfl
    (fun z zx => p.newB cu (zx.trans_lt l)) (fun z zx => p.newP cu (zx.trans_lt l))
  rw [e] at v
  exact v

end OmegaY.PTO.Pack
#print axioms OmegaY.PTO.Pack.insert
#print axioms OmegaY.PTO.Pack.old_code

