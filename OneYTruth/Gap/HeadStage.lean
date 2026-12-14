import OneYTruth.Gap.HeadStrip
import OneYTruth.Gap.Rank

/-! A subdivision of each stage into internal syntax depths and
additional operations. The dimension of the target stays k+2
for the system G_(k+1), independently of both depth variables. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Uniform
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V) {k : ℕ}

abbrev Phase (k : ℕ) :=
  Lex (Address (Num V) (O H) (k+1) × Lex (Num V × Num V))

noncomputable def compressed (p : Phase H k) : Address (Num V) (O H) (k+1) :=
  let (a,n) := ofLex p
  let (i,j) := ofLex n
  let (b,v) := ofLex a
  toLex (b,toLex fun t => if t = Fin.last k then refineAt H (ofLex v t) i j else ofLex v t)

theorem compressed_strict :
    letI := numOrder H
    StrictMono (compressed (k:=k) H) := by
  letI := numOrder H
  intro p q l
  let a := (ofLex p).1
  let b := (ofLex q).1
  let m := (ofLex p).2
  let n := (ofLex q).2
  let v := ofLex (ofLex a).2
  let w := ofLex (ofLex b).2
  rw [Prod.Lex.lt_iff]
  have pre (e : ∀ t, t < Fin.last k → v t = w t) :
      ∀ t, t < Fin.last k → (ofLex (ofLex (compressed H p)).2) t =
        (ofLex (ofLex (compressed H q)).2) t := by
    intro t ht
    simpa only [compressed,ofLex_toLex,if_neg ht.ne] using e t ht
  rcases Prod.Lex.lt_iff.mp l with l|⟨e,l⟩
  · rcases Prod.Lex.lt_iff.mp l with l|⟨e,t,f,g⟩
    · exact .inl l
    refine .inr ⟨e,t,?_,?_⟩
    · intro j hj
      have ne : j ≠ Fin.last k := (hj.trans_le (Fin.le_last _)).ne
      simp only [compressed,ofLex_toLex,Pi.toLex_apply,if_neg ne]
      exact f j hj
    · by_cases h : t = Fin.last k
      · simp only [compressed,ofLex_toLex,Pi.toLex_apply,if_pos h]
        exact refine_lt H (.inl g)
      · simp only [compressed,ofLex_toLex,Pi.toLex_apply,if_neg h]
        exact g
  · change a = b at e
    have eq : v = w := congrArg (fun u : Address (Num V) (O H) (k+1) =>
      ofLex (ofLex u).2) e
    refine .inr ⟨congrArg (fun u => (ofLex u).1) e,Fin.last k,pre (fun t _ => congrFun eq t),?_⟩
    simp only [compressed,ofLex_toLex,Pi.toLex_apply,if_true]
    exact refine_lt H (.inr ⟨congrFun eq _,Prod.Lex.lt_iff.mp l⟩)

variable {K X Z : Type} [LinearOrder X]

noncomputable def stamp (s : Rank.Family (O H) K X) (p : Phase H k) :=
  tick H s.rank (compressed H p)

theorem legal (s : Rank.Family (O H) K X) (p : Phase H k) :
    Monotone (ofLex (stamp H s p)) := tick_legal H s.strict _

theorem stamp_strict (s : Rank.Family (O H) K X) :
    letI := numOrder H
    StrictMono (stamp (k:=k) H s) := by
  letI := numOrder H
  exact (tick_strict H s.strict).comp (compressed_strict H)

theorem recursion (s : Rank.Family (O H) K X)
    (F : Phase H k → Z → (Phase H k → Z → Prop) → Prop)
    (R : Lex (Fin (k+2) → X) → Z → Prop)
    (sol : ∀ j z, Monotone (ofLex j) →
      (R j z ↔ translate (stamp H s) F j z (prev R j))) :
    letI := numOrder H
    ∃ G, ∀ i z, G i z ↔ F i z (prev G i) := by
  letI := numOrder H
  exact ⟨fun i => R (stamp H s i),
    pullback (stamp_strict H s) F R (fun i z => sol _ z (legal H s i))⟩

#print axioms compressed_strict
#print axioms recursion
end OmegaY.PTO.Gap.Thin.HeadClock
