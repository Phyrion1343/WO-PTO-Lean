import OneYTruth.Gap.RowGraph

/-! An order embedding for the actual recursion schedule, with space
after each address, including at the last band. -/
namespace OmegaY.PTO.Gap.Thin.RowRec
open Function Reduct BoundedDef RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadBackground (base)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {k r : ℕ} {N : Num V} {Γ : Set (X → U)} {Δ : Set (Y → U)}
noncomputable section

structure Schedule (D : PacketTower.Data H (k+2) N) (r : ℕ) where
  map : Index H k r → U
  mem : ∀ s, Mem V (map s) D.d
  lt : ∀ s t, Mem V (map s) (map t) ↔ s < t
  above : ∀ i, (∀ x y w, GridFormula.Word V (List.replicate (k+2) H.height) w →
      Graph.Pair V x N.val w → Graph.Entry V D.f x y → Mem V i y) →
      ∀ s, Mem V i (map s)
  room : ∀ s, ∃ i, Mem V i D.d ∧ Mem V (map s) i
  small : ∀ {X : Type} {Γ : Set (X → U)} {s : X → Index H k r} {i : X → U},
      Var H Γ s → Term Γ i → Def V Γ (fun x => map (s x) = i x)

theorem schedule (D : PacketTower.Data H (k+2) N) (r : ℕ) : Nonempty (Schedule D r) := by
  obtain ⟨w,p⟩ := anchors H
  let key := fun s : Index H k r => (base H).pair N.val (address w s)
  have legal (s : Index H k r) : GridFormula.Vertex V (k+2) N.val H.height (key s) :=
    ⟨_,_,(base H).pair_spec _ _,.inr rfl,address_word _ _⟩
  have ok (s) := D.grid.2.2.2.2.1 _ (legal s)
  let f := fun s => (ok s).choose
  have rd (s) : Graph.Entry V D.f (key s) (f s) := (ok s).choose_spec.1
  have mem (s) : Mem V (f s) D.d := (D.grid.2.2.2.2.2.1 _).mpr ⟨_,rd s⟩
  have lt (s t) (h : s < t) : Mem V (f s) (f t) :=
    (D.grid.2.2.2.2.2.2 _ _ _ _ ⟨rd s,rd t⟩).2.mp
      ⟨_,_,_,_,(base H).pair_spec _ _,(base H).pair_spec _ _,.inr ⟨rfl,address_lt p h⟩⟩
  refine ⟨⟨f,mem,fun s t => ⟨?_,lt s t⟩,fun i b s =>
    b _ _ _ (address_word w s) ((base H).pair_spec _ _) (rd s),?_,?_⟩⟩
  · intro h
    rcases lt_trichotomy s t with l|e|l
    · exact l
    · subst t; exact (irreflexive H _ h).elim
    · exact (irreflexive H _ (D.grid.2.2.1.2 _ (mem s) _ (lt _ _ l) _ h)).elim
  · intro s
    let z := push H s.target (push H (w (s.band.val+1)) (pack H k s.digits))
    have h : GridFormula.Word V (List.replicate (k+2) H.height) z :=
      word_push _ (word_push _ (pack_word _))
    obtain ⟨u,j,mj,pu,rj⟩ := D.rank N.val (.inr rfl) h
    refine ⟨j,mj,(D.grid.2.2.2.2.2.2 _ _ _ _ ⟨rd s,rj⟩).2.mp
      ⟨_,_,_,_,(base H).pair_spec _ _,pu,.inr ⟨rfl,prior (.inr ⟨rfl,prior (.inl ?_)⟩)⟩⟩⟩
    exact p (Nat.lt_succ_self _)
  · intro X Γ s i a b
    have g : GraphOf V Γ (fun x => key (s x)) :=
      cons_graph H (Term.const _) (address_graph w a)
    obtain ⟨t,q⟩ := PacketTower.parts H D.f
    apply (PacketTower.exists_mem (Term.const t) ((g Prod.fst (Map.fst Γ id) _ (Term.snd _ id)).and
      (Def.entry (Term.const D.f) (Term.snd _ id) (b.fst id)))).congr
    intro x
    constructor
    · rintro ⟨z,_,h,e⟩
      change key (s x) = z at h
      subst z
      exact ((ok (s x)).choose_spec.2 _ e).symm
    · intro h
      obtain ⟨u,m,d⟩ := rd (s x)
      exact ⟨_,(q _ m _ _ d).1,rfl,u,m,h ▸ d⟩
end
#print axioms schedule
end OmegaY.PTO.Gap.Thin.RowRec
