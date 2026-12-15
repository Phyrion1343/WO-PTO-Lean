import OneYTruth.BareGap.Collect

/-! Coherence of the union and all four clauses for the open history. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open Aux.Tower (Tree)
open scoped Classical
noncomputable section
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : ℕ → W → W → Prop} {C : Coding H P} {Γ : Set (X → U)} {Δ : Set (Y → U)}

open Levels Levels.History
variable (G : HeadData P) (h : Induct C)
    {i a v t : Space C} {j g b : W}
include h

theorem same (r : Runs P j g b) (p : Through (rel G C) (.inl j) i) :
    Same (rel G C) (.inl g) (log C) i := by
  intro a v t
  refine ⟨take r,fun u => ?_⟩
  obtain ⟨j',g',b',r',s⟩ := source u
  have d := lift_runs G C h r'
  exact (coherent (head G C h) (lift_runs G C h r) d p
    (d.2.2.2.1 _ _ _ _ s).1 a v t).mpr s

theorem final_row (r : Runs P j g b) :
    ∃ v t, Levels.Row (rel G C) (log C) (.inl j) (.inl b) v t := by
  obtain ⟨v,t,p⟩ := (lift_runs G C h r).2.2.2.2
  exact ⟨v,t,take r p⟩

theorem strict (full : ∀ j, Head.Ord P j → ∃ g b, Runs P j g b)
    (exhaust : ∀ z, ∃ j g b, Runs P j g b ∧ Mem P z b) :
    Bare.Strict (rel G C) (cap C) (log C) (whole C) := by
  have inside {i : Space C} {j : W} (o : Head.Ord P j)
      (l : Through (rel G C) (.inl j) i) : mem i (cap C) :=
    l.elim (fun m => (cap_ord C G).1 _ ((below_cap C _).mpr ⟨j,o,rfl⟩) _ m)
      (fun e => (below_cap C _).mpr ⟨j,o,e⟩)
  refine ⟨cap_ord C G,?_,?_,?_,?_⟩
  · intro x m
    obtain ⟨y,⟨j,g,b,r,u⟩,rfl⟩ := (in_log C _).mp m
    obtain ⟨i,a,v,t,l,p⟩ := (lift_runs G C h r).2.1 (.inl y) u
    exact ⟨_,_,_,_,inside r.1 l,p⟩
  · intro i l
    obtain ⟨j,o,rfl⟩ := (below_cap C _).mp l
    obtain ⟨g,b,r⟩ := full j o
    exact ⟨_,final_row G h r⟩
  · intro i a v t r
    obtain ⟨j,g,b,d,p⟩ := source r
    have l := lift_runs G C h d
    have f := l.2.2.2.1 _ _ _ _ p
    exact check_move f (.inl (inside d.1 f.1)) fun u m => same G h d (f.1.trans l.1 m)
  intro x
  rw [show Mem (rel G C) x (whole C) ↔ _ from in_whole C x]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨j,g,b,r,l⟩ := exhaust z
    obtain ⟨v,t,p⟩ := final_row G h r
    exact ⟨_,_,_,_,p,l⟩
  rintro ⟨i,a,v,t,r,m⟩
  obtain ⟨j,g,b,d,p⟩ := source r
  obtain ⟨_,⟨u,e⟩,_⟩ := (window G C h).record_preimage (g:=g) p
  subst a
  obtain ⟨z,_,rfl⟩ := (pure _ _).mp m
  exact ⟨z,rfl⟩

#print axioms strict
end
end OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
