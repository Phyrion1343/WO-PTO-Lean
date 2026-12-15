import OneYTruth.BareGap.MapFormula

/-! Transport of the local rules, the initial states of a single width fibre, and the child relation. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}

namespace Syntax
open Transfer Fml
variable {W : ℕ → N → N → Prop} {P : N → Prop}


variable {L : Names r} {R : RawModel W} (J : View L R)

def rulesF (L : Names r) (d : ℕ) : Fml :=
  (.and (all' 0 (arr (alive L (.var 0)) (every fun i => (all' 8 (all' 9 (all' 10 (arr (edge L (.var 0) i (.var 8) (.var 9) (.var 10)) (.and (leF L (.var 8) (.var 9))
      (.and (ltF L (.var 9) (.var 10))
      (ltF L (.var 10) (width (.var 0))))))))))))
      (.and (all' 0 (all' 1 (arr (alive L (.var 0)) (arr (atom L (some L.step) (.var 0) (.var 1)) (.ex 2 (task L (.var 0) (.var 1) (.var 2)))))))
      (.and (all' 0 (all' 1 (arr (alive L (.var 0)) (arr (task L (.var 0) (.var 1) .zero) (.and (alive L (.var 1))
      (.and (ltF L (width (.var 1)) (width (.var 0)))
      (every fun i => (all' 8 (all' 9 (all' 10 (arr (edge L (.var 1) i (.var 8) (.var 9) (.var 10)) (edge L (.var 0) i (.var 8) (.var 9) (.var 10)))))))))))))
      (all' 0 (all' 1 (all' 2 (arr (alive L (.var 0)) (arr (task L (.var 0) (.var 1) (.app .succ (.var 2))) (.ex 3 (.and (someF fun k => (.ex 4 (.ex 5 (.ex 6 (.ex 7 (copyF L d k))))))
      (task L (.var 3) (.var 1) (.var 2))))))))))))

set_option linter.unusedSimpArgs false in
theorem pure_rules (L : Names r) (d : ℕ) : (rulesF L d).Pure := by
  simp [rulesF,pure_copy,edge,task,alive,ltF,leF,pure_atom,all',arr,alt,Fml.Pure,pure_flag,pure_every,pure_some]

set_option linter.unusedSimpArgs false in
theorem real_rules (σ : ℕ → N) (d : ℕ) :
    (rulesF L d).Real W P σ ↔ J.board.Rules R.M d (W L.step) := by
  simp (disch := decide) only [rulesF,real_copy J,real_all,real_arr,real_alt,real_every,real_some,real_flag,Real,
    real_task J,real_alive J,real_edge J,real_leF J,real_ltF J,real_eq J,real_test J,val_width,
    val_idx,val_num,val,Op.act,Fin.val_ofNat,Function.update_self,Function.update_of_ne]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,b,c,e⟩,
    fun h => ⟨h.shape,h.beginRun,h.done,h.advance⟩⟩

def enter (L : Names r) (m : ℕ) : Fml :=
  (.and (all' 0 (all' 1 (arr (atom L (some L.sub) (.app .root (.var 0)) (.var 1)) (arr (atom L (some L.dom) (.var 1) (.var 1)) (.and (alive L (.app .state (.app .root (.var 0))))
      (atom L none (width (.app .state (.app .root (.var 0)))) (num m)))))))
      (all' 0 (all' 1 (arr (atom L (some L.child) (.var 0) (.var 1)) (atom L (some L.step) (.app .state (.var 0)) (.app .state (.var 1)))))))

set_option linter.unusedSimpArgs false in
theorem pure_enter (L : Names r) (m : ℕ) : (enter L m).Pure := by
  simp [enter,edge,task,alive,ltF,leF,pure_atom,all',arr,alt,Fml.Pure,pure_flag,pure_every,pure_some]

def Entry (J : View L R) (m : ℕ) :=
  (∀ n x, W L.sub (J.root n) x → W L.dom x x →
    J.board.mark (J.state (J.root n)) ∧
      J.board.width (J.state (J.root n)) = Start.numeral R.M m) ∧
  ∀ x y, W L.child x y → W L.step (J.state x) (J.state y)

set_option linter.unusedSimpArgs false in
theorem real_enter (σ : ℕ → N) (m : ℕ) :
    (enter L m).Real W P σ ↔ Entry J m := by
  simp (disch := decide) only [enter,Entry,real_all,real_arr,real_alt,real_every,real_some,real_flag,Real,
    real_task J,real_alive J,real_edge J,real_leF J,real_ltF J,real_eq J,real_test J,val_width,
    val_idx,val_num,val,Op.act,Fin.val_ofNat,Function.update_self,Function.update_of_ne]
  rfl

theorem move (h : Transfer standard W P) {S : RawModel standard} (I : View L S)
    {m : ℕ} (t : I.board.Rules S.M d (standard L.step)) (a : Entry I m) :
    J.board.Rules R.M d (W L.step) ∧ Entry J m := by
  constructor
  · exact (real_rules J (P := P) (fun _ => 0) d).mp
      (h.truth _ (pure_rules L d) (fun σ => (real_rules I σ d).mpr t) _)
  · exact (real_enter J (P := P) (fun _ => 0) m).mp
      (h.truth _ (pure_enter L m) (fun σ => (real_enter I σ m).mpr a) _)

#print axioms move
end Syntax

end OneY.PairPTO.ACA.Geo.Mixed
