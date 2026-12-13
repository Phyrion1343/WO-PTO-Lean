import OneYTruth.ACA.PairFormula
import OneYTruth.PairPTO.PairIdeal

/-!
# Auditing the binary-set presentation on standard numbers

Both witnesses are arbitrary. A clause preserving the full positive table
on a coded tuple gives finite reflection on every requested subdiagram.
Conversely, reflecting one finite list of true facts suffices to preserve
the whole table. The induction premise is kept relative to the chosen
second-order part throughout.
-/
namespace OneY.PairPTO.ACA
open OneY.RootIndexed Sparse.Least

theorem PairClause.ReflectAll.to_finite {L : Nat → Nat → Prop}
    {R : Nat → Nat → Nat → Nat → Prop} (a : PairClause.ReflectAll L R) :
    FiniteReflection L (fun _ => True) R := by
  intro G c K θ β f needs hc rep _ bound ctrl valid adm endpt
  let t := pack f G.size
  have at_t (i : Nat) (hi : i < G.size) : entry t i = f i := entry_pack f hi
  have inc : PairClause.Sorted L G.size t := by
    intro i j ij jn
    rw [at_t i (ij.trans jn), at_t j jn]
    exact rep.ordered i j ij jn
  have low : PairClause.Bound L G.size t β := by
    intro i hin
    rw [at_t i hin]
    exact bound i hin
  obtain ⟨s,ordered,fixed,below,keep,top⟩ :=
    a G.size c K θ β t (f c) hc (at_t c hc) inc low ctrl
  refine ⟨entry s,⟨fun _ _ => trivial,ordered,?_⟩,?_,below,?_⟩
  · intro d hd
    obtain ⟨ip,py,yn⟩ := G.valid d hd
    have pn := py.trans yn
    apply keep d.layer d.root d.parent d.child ip py yn
    rw [at_t d.root (lt_of_le_of_lt ip pn), at_t d.parent pn, at_t d.child yn]
    exact rep.relations d hd
  · intro i ic
    exact (fixed i ic).trans (at_t i (ic.trans hc))
  · intro d hd
    obtain ⟨ip,pn⟩ := valid d hd
    have dn := lt_of_le_of_lt ip pn
    apply top d.layer d.root d.parent ip pn
    · rw [at_t d.root dn]
      exact adm d hd
    · rw [at_t d.root dn, at_t d.parent pn]
      exact endpt d hd

namespace Second
open PairClause PairSyntax

/-- Witnesses are sets of single numbers, via Cantor pairs. -/
def orderSet (L : Nat → Prop) (x y : Nat) := L (Nat.pair x y)

def atomSet (E : Nat → Prop) (k p x y : Nat) :=
  E (Nat.pair (Nat.pair k p) (Nat.pair x y))

theorem decode_nat (U : Nat → Prop) : decode standard U = orderSet U := by
  funext x y
  apply propext
  unfold decode
  rw [standard_left,standard_right]
  constructor
  · rintro ⟨z, hx, hy, hz⟩
    unfold orderSet
    rw [← hx, ← hy, Nat.pair_unpair]
    exact hz
  · exact fun h => ⟨Nat.pair x y,by simp,by simp,h⟩

private noncomputable def natData (r : Nat) (L E : Nat → Prop) :
    Reading (language standard r L E) where
  G := Transfer.PairGraph.nat standard_left standard_right
  lookup := Transfer.fetch
  get := standard_fetch

variable {r : Nat} {L E : Nat → Prop}

private theorem nat_edge : (natData r L E).R = atomSet E := by
  funext k p x y
  change decode standard E (Nat.pair k p) (Nat.pair x y) = _
  rw [decode_nat]
  rfl

private theorem nat_entry : (natData r L E).val = entry := by
  funext x y
  exact Transfer.fetch_pair x y

private theorem nat_order : language standard r L E 0 = orderSet L := decode_nat L

private theorem nat_less : language standard r L E 2 = (fun x y => x < y) := standard_less

private theorem nat_layers : language standard r L E 6 = (fun x _ => x < r) := standard_layer r

private theorem reflect_iff :
    (natData r L E).ImpliesReflect ↔ ReflectAll (orderSet L) (atomSet E) := by
  simp only [Reading.ImpliesReflect,Reading.Inc,Reading.Low,Reading.Keep,Reading.End,
    nat_less,nat_order,nat_entry,nat_edge,Nat.not_lt,ReflectAll,Sorted,Bound,Keep,Endpoint]

def Witness (r : Nat) (L E : Nat → Prop) : Prop :=
  (∀ x, ¬ orderSet L x x) ∧ (∀ x y z, orderSet L x y → orderSet L y z → orderSet L x z) ∧
  (∀ x y, orderSet L x y ∨ x = y ∨ orderSet L y x) ∧
  ∃ W : Pair r (orderSet L), W.rel = atomSet E

theorem body_iff_witness (ρ : Nat → Nat) (P : Nat → Prop) :
    body.Real (language standard r L E) P ρ ↔ Witness r L E := by
  rw [(natData r L E).real_body]
  constructor
  · intro h
    have seed := h.seed
    have shape := h.shape
    have weak := h.weaken
    have ord := h.irrefl
    have tr := h.trans
    have tot := h.total
    rw [nat_order,nat_layers,nat_edge] at seed shape
    rw [nat_order,nat_edge] at weak
    rw [nat_order] at ord tr tot
    obtain ⟨a,b,lt,init⟩ := seed
    exact ⟨ord,tr,tot,⟨atomSet E,a,b,lt,fun {u v x y} => shape u v x y,
      fun {u i j x y} => weak u i j x y,init,(reflect_iff.mp h.reflect).to_finite⟩,rfl⟩
  · rintro ⟨ord,tr,tot,W,h⟩
    constructor
    · rw [nat_order]; exact ord
    · rw [nat_order]; exact tr
    · rw [nat_order]; exact tot
    · rw [nat_order,nat_layers,nat_edge,← h]
      exact ⟨W.left,W.right,W.ordered,W.initial⟩
    · rw [nat_order,nat_layers,nat_edge,← h]
      exact fun _ _ _ _ => W.shape
    · rw [nat_order,nat_edge,← h]
      exact fun _ _ _ _ _ => W.weaken
    · rw [reflect_iff,← h]; exact reflect_all W

theorem reflection_nat (D : (Nat → Prop) → Prop) (ρ : Nat → Nat) (η : Nat → Nat → Prop)
    (r : Nat) :
    (reflection r).Real standard D ρ η ↔
      ∃ L, D L ∧ ∃ E, D E ∧ Witness r L E ∧ Induct D (orderSet L) := by
  rw [real_reflection (fun _ => False)]
  simp only [body_iff_witness,decode_nat]

theorem reflection_pairSentence (M : Ideal) (ρ : Nat → Nat) (η : Nat → Nat → Prop)
    (h : (reflection r).Real standard M.sets ρ η) : M.PairSentence r := by
  obtain ⟨L,hL,E,hE,⟨irr,tr,tot,W,rel⟩,ti⟩ := (reflection_nat _ _ _ _).mp h
  refine ⟨Nat,orderSet L,W,natural,irr,fun {_ _ _} => tr _ _ _,tot,?_,?_⟩
  · constructor
    · exact M.prfun (Primrec.id : Primrec (fun n : Nat => n))
    · exact ((M.has_nat L).mpr hL).comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)
    · rw [rel]
      exact ((M.has_nat E).mpr hE).comp (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  · rintro ⟨f,hf,lt⟩
    have range : M.Has (fun x => ∃ i, f i = x) := M.ex_nat (P := fun x i => f i = x)
      ((show M.Has (fun z : Nat × Nat => f z.1 = z.2) from hf).comp (Primrec.snd.pair Primrec.fst))
    have avoid := ti _ ((M.has_nat _).mp range.not) (by
      rintro x pre ⟨i,rfl⟩
      exact pre _ (lt i) ⟨i+1,rfl⟩)
    exact avoid (f 0) ⟨0,rfl⟩

end Second
end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.Second.reflection_pairSentence

