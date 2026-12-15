import OneYTruth.BareGap.Union

/-! An internal chart for a single block. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO.ACA.Second Reduct Formula Function
variable {U : Type} {V : ℕ → U → U → Prop} {g : U}

def IdentityEntry {V : ℕ → U → U → Prop} (z : Old V) (x : Old V) :=
  ∃ a, Head.Ord (part V) a ∧ Index.Triple (part V) x z a a

theorem unitChart (H : HeadData V) {z : Old V} {N : U}
    (o : Head.Ord V N) (m : ∀ i, Mem V i N ↔ i = z.val)
    (q : Collect V (IdentityEntry z) g) : Index.Times V H.height N H.height := by
  have clean : ∀ p, Mem V p g → ∃ a, Mem V a H.height ∧ Index.Triple V p z.val a a := by
    intro p u
    obtain ⟨x,rfl,a,t,b,d,e⟩ := (q p).mp u
    exact ⟨a.val,(H.height_iff _).mpr t,b.val,(Image.pair_part H _ _ _).mp d,
      (Image.pair_part H _ _ _).mp e⟩
  have total : ∀ i, Mem V i H.height → Index.Row V g z.val i i := by
    intro i mi
    let a : Old V := ⟨i,((H.ordinals _).mp mi).1⟩
    obtain ⟨b,d⟩ := Image.pair H.model z a
    obtain ⟨x,e⟩ := Image.pair H.model b a
    exact ⟨x.val,(q _).mpr ⟨x,rfl,a,(H.height_iff _).mp mi,b,d,e⟩,b.val,
      (Image.pair_part H _ _ _).mp d,(Image.pair_part H _ _ _).mp e⟩
  have form {i j r : U} (l : Index.Row V g i j r) : i = z.val ∧ r = j := by
    obtain ⟨p,h,t⟩ := l
    obtain ⟨a,_,u⟩ := clean p h
    obtain ⟨e,f,k⟩ := t.injective u
    exact ⟨e,k.trans f.symm⟩
  refine ⟨H.height_ord,o,H.height_ord,g,?_,?_,?_,?_⟩
  · intro x e
    obtain ⟨a,t,u⟩ := clean x e
    exact ⟨z.val,a,a,⟨(m _).mpr rfl,t⟩,t,u⟩
  · intro i j e
    obtain rfl := (m i).mp e.1
    exact ⟨_,total j e.2⟩
  · exact fun r e => ⟨_,_,total r e⟩
  intro i j r l b c s t
  obtain ⟨a,rfl⟩ := form l
  obtain ⟨e,rfl⟩ := form t
  simp [Index.Before,a,e,Canonical.irreflexive H]

theorem one_of_collect (M : Ground V) (graph : ∃ g, Collect V LogEntry g)
    (chart : ∀ z : Old V, ∃ g, Collect V (IdentityEntry z) g) :
    Global M.toHeadData 1 := by
  let H := M.toHeadData
  obtain ⟨N,h,y⟩ := Check.in_omega H 1
  have mn := H.height_ord.1 _ (Canonical.omega_below H) _ ((H.numbers _).mp y)
  obtain ⟨z,p,d⟩ := show Check.NatAt V 1 N from h
  have e (i) : Mem V i N ↔ i = z :=
    ⟨fun l => ((d i).mp l).resolve_left (p i),fun l => (d i).mpr (.inr l)⟩
  let Z : Old V := ⟨z,((H.ordinals _).mp (H.height_ord.1 _ mn _ ((e _).mpr rfl))).1⟩
  obtain ⟨g,c⟩ := chart Z
  obtain ⟨k,t⟩ := graph
  exact (Global.one_iff _).mpr ⟨N,k,h,unitChart H ((H.ordinals _).mp mn).2 e c,
    Union.strict H t M.vl⟩

#print axioms one_of_collect
end OmegaY.PTO.Gap.Thin.Bare
