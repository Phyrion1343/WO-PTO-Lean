import OneYTruth.BareGap.Access

/-! A graph in the extension enumerating the old height would yield a bounded-definable enumeration in the source. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Num V} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open BoundedDef Envelope
namespace Model
variable (M : Model H b S P) {C : Coding H P}

theorem no_extension (q : HeadClock.Model.Query S C) (F : Copy C M.head)
    (h : Envelope.Induct C) (no : ¬∃ f, Graph.Surj V f H.omega H.height) :
    ¬∃ f, Graph.Surj (rel M.head C) f (.inl M.head.omega) (.inl M.head.height) := by
  rintro ⟨f,r⟩
  let n := fun i : Num V => (Sum.inl (F.num i).val : Space C)
  let o := fun j : O H => (Sum.inl (M.idx (M.base j)) : Space C)
  let R := fun i j => Graph.Entry (rel M.head C) f (n i) (o j)
  have d : DefGraph H R := by
    intro X Γ i u p t
    exact entry_read M.head h f (F.num_read (i:=i) p) (M.base_read q (i:=u) t)
  have y (w : Space C) : mem w (.inl M.head.height) ↔ ∃ i, o i = w := by
    cases w with
    | inl x => simpa [o,Envelope.mem,Envelope.base] using M.heights_iff q F x
    | inr a => simp [o,Envelope.mem,kids]
  apply no
  apply d.surj
  · intro i
    obtain ⟨z,e,_⟩ := r.1.2 (n i) ((M.head.numbers _).mp (F.num i).property)
    obtain ⟨j,rfl⟩ := (y z).mp ((r.2 _).mpr ⟨_,e⟩)
    refine ⟨j,e,fun k t => ?_⟩
    have a : o k = o j := r.1.single t e
    have b : M.base k = M.base j := M.idx.injective (Sum.inl.inj a)
    exact (base_lt H _).injective (congrArg Subtype.val b)
  intro j
  obtain ⟨x,t⟩ := (r.2 _).mp ((y _).mpr ⟨j,rfl⟩)
  obtain ⟨z,m,rfl⟩ := (Envelope.pure _ _).mp (r.1.domain t)
  obtain ⟨i,e⟩ := F.num.surjective ⟨z,(M.head.numbers _).mpr m⟩
  have a : n i = .inl z := congrArg (fun x : Num P => (Sum.inl x.val : Space C)) e
  exact ⟨i,by unfold R; rw [a]; exact t⟩

#print axioms no_extension
end Model

end OmegaY.PTO.Gap.Thin.HeadClock.Segment
