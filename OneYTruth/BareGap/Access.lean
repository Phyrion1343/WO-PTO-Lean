import OneYTruth.BareGap.Height

/-! Entries at ground arguments can be read by bounded tests even if the graph itself is a newly collected class. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open Aux.Tower (Tree)
open scoped Classical
noncomputable section
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : ℕ → W → W → Prop} {C : Coding H P} {Γ : Set (X → U)} {Δ : Set (Y → U)}

variable (G : HeadData P) (h : Induct C)
include G h

theorem pair_read {z : Space C} {a b : W}
    (p : Graph.Pair (rel G C) z (.inl a) (.inl b)) :
    ∃ t, z = .inl t ∧ Graph.Pair P t a b := by
  obtain ⟨t,q⟩ := Levels.History.pair_exists G a b
  exact ⟨t,Val.Bounded.pair_unique (head G C h) p (((window G C h).toPassage.pair _ _ _).mp q),q⟩

theorem entry_iff (f : Space C) (a b : W) :
    Graph.Entry (rel G C) f (.inl a) (.inl b) ↔
      ∃ z, mem (.inl z) f ∧ Graph.Pair P z a b := by
  constructor
  · rintro ⟨z,m,p⟩
    obtain ⟨u,rfl,q⟩ := pair_read G h p
    exact ⟨_,m,q⟩
  rintro ⟨z,m,p⟩
  exact ⟨.inl z,m,((window G C h).toPassage.pair _ _ _).mp p⟩

omit G h in
theorem coded_pair {a b c : X → W}
    (t : C.Computed Γ c) (r : C.Computed Γ a) (s : C.Computed Γ b) :
    Def V Γ (fun x => Graph.Pair P (c x) (a x) (b x)) := by
  let σ := fun x (i : ℕ) => if i = 0 then c x else if i = 1 then a x else b x
  have d (i) : C.Computed Γ (fun x => σ x i) := by
    by_cases e : i = 0
    · subst i; exact t
    by_cases g : i = 1
    · subst i; exact r
    simp only [σ,if_neg e,if_neg g]; exact s
  have u := Coding.Computed.pure (Val.pair_matrix 0 1 2) σ d
  refine u.congr fun x => ?_
  rw [EdgeCode.Sat,Graph.pair_real]
  rfl

theorem entry_read (f : Space C) {a b : X → W}
    (r : C.Computed Γ a) (s : C.Computed Γ b) :
    Def V Γ (fun x => Graph.Entry (rel G C) f (.inl (a x)) (.inl (b x))) := by
  have d := Coding.Computed.ex (C:=C) (P:=fun x z => mem (.inl z) f ∧ Graph.Pair P z (a x) (b x))
    ((apply_unary (C:=C) (Q:=base f) (members f) (Coding.Computed.new C Γ)).and
      (coded_pair (Coding.Computed.new C Γ) (r.fst _) (s.fst _)))
  exact d.congr fun _ => (entry_iff G h f _ _).symm

#print axioms entry_read
end
end OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
