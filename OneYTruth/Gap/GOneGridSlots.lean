import OneYTruth.Gap.GOneGridQuery

/-! Reading a row number and its single ordinal coordinate from the grid.
The extra position at the end is reserved for the successor definitions. -/
namespace OmegaY.PTO.Gap.Thin.GOne
open Function Reduct RowRec BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadBackground (base)
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N n : Num V} {o : U} {Γ : Set (X → U)} {s t : Idx H} {i j : U}
  {l u v : Num V} {x y : Axis H}
noncomputable section

def word (H : HeadData V) (x : Axis H) := pack H 1 (fun _ => x)

def address1 (H : HeadData V) (u : Num V) (x : Axis H) :=
  (base H).pair u.val (word H x)

theorem word_ok (x : Axis H) :
    GridFormula.Word V (List.replicate 1 H.height) (word H x) := pack_word _

theorem word_earlier (p : x < y) :
    GridFormula.Earlier V 1 (word H x) (word H y) :=
  prior (k := 0) (.inl p)

theorem address_small {u : X → Num V} {x : X → Axis H}
    (a : Term Γ (fun t => (u t).val)) (b : Point H Γ x) :
    GraphOf V Γ (fun t => address1 H (u t) (x t)) :=
  cons_graph H a (pack_graph (k := 1) (f := fun t _ => x t) (fun _ => b))

variable (D : PacketTower.Data H 1 N)

def EntryAt (u : Num V) (x : Axis H) (i : U) := Graph.Entry V D.f (address1 H u x) i

theorem entry_small {u : X → Num V} {x : X → Axis H} {i : X → U}
    (a : Term Γ (fun t => (u t).val)) (b : Point H Γ x) (c : Term Γ i) :
    Def V Γ (fun t => EntryAt D (u t) (x t) (i t)) := by
  obtain ⟨r,p⟩ := PacketTower.parts H D.f
  have g := address_small (u := u) a b
  apply (PacketTower.exists_mem (Term.const r) ((g Prod.fst (Map.fst Γ id) _ (Term.snd _ id)).and
    (Def.entry (Term.const D.f) (Term.snd _ id) (c.fst id)))).congr
  intro t
  constructor
  · rintro ⟨z,_,e,q⟩
    change address1 H (u t) (x t) = z at e
    subst z
    exact q
  rintro ⟨z,m,h⟩
  exact ⟨_,(p _ m _ _ h).1,rfl,z,m,h⟩

def Found (l : Num V) (s : Idx H) (i : U) :=
  ∃ u x, Place l s u x ∧ EntryAt D u x i

theorem found_small (l : Num V) {s : X → Idx H} {i : X → U}
    (a : Var H Γ s) (b : Term Γ i) :
    Def V Γ (fun t => Found D l (s t) (i t)) := by
  refine Def.existsNum H ?_
  intro Y Δ π m u c
  refine exAxis ?_
  intro Z Θ ρ r x d
  let v := m.trans r
  exact (place_small l (u:=u ∘ ρ) (a.comp v) (r.term c) d).and
    (entry_small D (u:=u ∘ ρ) (r.term c) d (v.term b))

theorem unique_at (x : Axis H) (h : number H u < number H N) :
    Graph.UniqueAt V D.f (address1 H u x) :=
  D.grid.2.2.2.2.1 _ ⟨_,_,(base H).pair_spec _ _,.inl h,word_ok x⟩

theorem entry_lt (p : EntryAt D u x i) (q : EntryAt D v y j)
    (r : number H u < number H v ∨ u = v ∧ x < y) : Mem V i j := by
  refine (D.grid.2.2.2.2.2.2 _ _ _ _ ⟨p,q⟩).2.mp
    ⟨_,_,_,_,(base H).pair_spec _ _,(base H).pair_spec _ _,?_⟩
  exact r.imp id (fun h => ⟨congrArg Subtype.val h.1,word_earlier h.2⟩)

end
#print axioms found_small
#print axioms entry_lt
end OmegaY.PTO.Gap.Thin.GOne
