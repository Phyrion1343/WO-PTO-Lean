import OneYTruth.BareGap.Bits

/-! The entire positive diagram is one internally coded object. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Bits
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix DiagramCode
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {k : ℕ} {R : InternalHull.Rel k r (Axis H)}

theorem readable (P : PairGraph.Defines H A.pair) (rep : Search.Query H R)
    (b : Axis H) (j : Fin r) (q : Key k (Axis H)) (v : ∀ i, ValidDigit H (q i))
    (n : Num V) :
    letI := numOrder H
    ∀ f : Tuple n (Axis H), TupleCode.Coded H n f →
      Reals V (AllAt A (table R b (InternalHull.Price j q) f)) := by
  letI := numOrder H
  intro f code
  obtain ⟨g,l,w⟩ := code
  let Γ : Set (Num V → U) := {Subtype.val}
  have t : TupleVar H Γ (fun _ => n) (fun _ => g) (fun _ => f) :=
    ⟨Term.const _,Term.const _,fun _ => ⟨l,w⟩⟩
  have key : KeyVar H Γ (fun _ => q) := ⟨fun _ => v,fun _ => Eval.constAxis _⟩
  have e : Term Γ (fun x => x.val) := .inl rfl
  have u : Def V Γ (AllAt A (table R b (InternalHull.Price j q) f)) := by
    unfold AllAt
    refine Def.and (Def.finite H.height ?_) (Def.finite H.height ?_)
    · intro i
      refine Def.forms (num_lt H) (n := fun _ => n) t.width H ?_
      intro Y Δ π m s a
      refine Def.ix (num_lt H) (n := fun _ => n) (m.term t.width) H ?_
      intro Z Λ ρ h y p
      refine Def.ix (num_lt H) (n := fun _ => n) (h.term (m.term t.width)) H ?_
      intro B Θ σ c z r
      let u := m.trans (h.trans c)
      have hit := address P (n := n) (s := fun w => s (ρ (σ w))) (u := fun w => y (σ w))
        (v := fun w => some (z w)) (z := π ∘ ρ ∘ σ) i (u.term e)
        (fun k => c.term (h.term (a k))) (c.term p) r
      exact hit.imp (rep _ u i (((t.comp m).key (s := s) a).comp (h.trans c))
        ((t.comp u).atIndex (u := fun w => y (σ w)) (c.term p))
        ((t.comp u).atIndex (u := z) r) (fun w => TupleCode.below (t.coded n) _))
    intro i
    refine Def.forms (num_lt H) (n := fun _ => n) t.width H ?_
    intro Y Δ π m s a
    refine Def.ix (num_lt H) (n := fun _ => n) (m.term t.width) H ?_
    intro Z Λ ρ h y p
    let u := m.trans h
    have hit := address P (n := n) (s := s ∘ ρ) (u := y)
      (v := fun _ => none) (z := π ∘ ρ) i (u.term e)
      (fun k => h.term (a k)) p (u.term t.width)
    have moved := ((t.comp m).key (s := s) a).comp h
    exact hit.imp ((moved.earlier (key.comp u) i j).and
      (rep _ u i moved ((t.comp u).atIndex (u := y) p) (Eval.constAxis b)
        (fun w => TupleCode.below (t.coded n) _)))
  exact u.reals H

theorem code (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (P : PairGraph.Defines H A.pair) (rep : Search.Query H R)
    (b : Axis H) (p : Profile k r (Axis H)) (v : ∀ i, ValidDigit H ((ofLex p).2 i))
    (n : Num V) :
    letI := numOrder H
    ∀ f : Tuple n (Axis H), TupleCode.Coded H n f → DiagramCode.Coded A n (table R b p f) := by
  letI := numOrder H
  intro f q
  have data := readable P rep b (ofLex p).1 (ofLex p).2 v n f q
  obtain ⟨m,bd⟩ := DiagramCode.bound h (FiniteBits.pair_bound F h law mix) n k r
  obtain ⟨u,e⟩ := FiniteBits.encode h F data m
  exact ⟨u,fun _ _ _ _ => (e _ (bd _ _ _ _)).trans (at_inner h _),
    fun _ _ _ => (e _ (bd _ _ _ _)).trans (at_end h _)⟩

#print axioms code
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Bits
