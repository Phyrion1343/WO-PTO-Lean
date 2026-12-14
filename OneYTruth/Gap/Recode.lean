import OneYTruth.Gap.Enumeration

/-!
# From an internal enumeration to the real coding its order

A unary projection graph is a set of Kuratowski pairs in the outer
structure. For the order code, these two graphs are the only numerical
operations needed. The source function is supplied by the head itself.
-/
namespace OmegaY.PTO.Gap.Thin.Enumeration
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula
variable {U : Type} {V : ℕ → U → U → Prop} {σ : ℕ → U}
  {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}

def compareAt := bounded 8 12 (bounded 9 12 (bounded 10 13 (bounded 11 13
  (.and (Delta.entry 14 0 8) (.and (Delta.entry 15 0 9) (.and (Delta.entry 16 8 10)
    (.and (Delta.entry 16 9 11) (bel 10 11))))))))

theorem small : Matrix true compareAt :=
  .bd _ _ (by decide) (.bd _ _ (by decide) (.bd _ _ (by decide) (.bd _ _ (by decide)
    (.both (Delta.entry_small (.inr (by decide))) (.both (Delta.entry_small (.inr (by decide)))
      (.both (Delta.entry_small (.inr (by decide)))
        (.both (Delta.entry_small (.inr (by decide))) (.mem _ _))))))))

theorem fresh : ¬compareAt.free false 2 := by
  simp [compareAt,bounded,bel,free,Delta.entry,Delta.dbl,alt]

def Test (V : ℕ → U → U → Prop) (w a l r f z : U) :=
  ∃ i, Mem V i w ∧ ∃ j, Mem V j w ∧ ∃ x, Mem V x a ∧ ∃ y, Mem V y a ∧
    Graph.Entry V l z i ∧ Graph.Entry V r z j ∧ Graph.Entry V f i x ∧
    Graph.Entry V f j y ∧ Mem V x y

theorem compareAt_real :
    compareAt.Real V D σ ζ ↔ Test V (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 0) := by
  simp (disch := first | decide | unfold Delta.Clean; omega) only
    [compareAt,Test,bounded,bel,Mem,Real,Delta.entry_real,update_self,update_of_ne]

structure Projections (V : ℕ → U → U → Prop) where
  l : U
  r : U
  left : ∀ i j : Num V, Graph.Entry V l i.val j.val ↔ Tests V Raw.fstIndex i j
  right : ∀ i j : Num V, Graph.Entry V r i.val j.val ↔ Tests V Raw.sndIndex i j

def Projections.ofGraphs (G : Delta.Graphs V) : Projections V where
  l := G.graph Raw.fstIndex
  r := G.graph Raw.sndIndex
  left _ _ := (G.spec _ _ _).symm
  right _ _ := (G.spec _ _ _).symm

variable {H : HeadData V} {E : Axis H}

def Lists (H : HeadData V) {E : Axis H} (g : U) (d : Num V ≃ Set.Iic E) :=
  ∀ (i : Num V) z, z < a H → (Graph.Entry V g i.val (Axis.val z) ↔ (d i).val = z)

theorem orderCode [Nonempty U] (A : Frame V (fun _ => True)) (P : Projections V)
    (hi : E < a H) {g : U} {d : Num V ≃ Set.Iic E} (list : Lists H g d) :
    ∃ l, RealObj V l ∧ ∀ i j, Sentence.decode (Tests V) (Reduct.read V l) i j ↔
      (d i).val < (d j).val := by
  letI := A.sorts.num
  obtain ⟨R,_⟩ := A.aca.pa
  let σ : ℕ → U := update (update (update (update (fun _ => H.omega)
    13 H.height) 14 P.l) 15 P.r) 16 g
  obtain ⟨l,h⟩ := Canonical.separate H compareAt small fresh σ
  simp (disch := decide) only [compareAt_real,σ,update_self,update_of_ne] at h
  refine ⟨l,fun z m => (H.numbers _).mpr ((h z).mp m).1,fun i j => ?_⟩
  constructor
  · rintro ⟨z,c,b,m⟩
    obtain ⟨_,x,mx,y,my,s,ms,t,mt,jx,jy,p,q,st⟩ := (h z.val).mp m
    have hx := (R.fst_graph z ⟨x,(H.numbers x).mpr mx⟩).mp ((P.left _ _).mp jx)
    have hy := (R.snd_graph z ⟨y,(H.numbers y).mpr my⟩).mp ((P.right _ _).mp jy)
    have ex : i.val = x := congrArg Subtype.val (((R.fst_graph z i).mp c).trans hx.symm)
    have ey : j.val = y := congrArg Subtype.val (((R.snd_graph z j).mp b).trans hy.symm)
    subst x; subst y
    obtain ⟨u,hu,rfl⟩ := ((chart H).old _).mp ms
    obtain ⟨v,hv,rfl⟩ := ((chart H).old _).mp mt
    rw [(list i u hu).mp p,(list j v hv).mp q]
    exact st
  · intro t
    have x := (d i).property.trans_lt hi
    have y := (d j).property.trans_lt hi
    let z := R.pair i j
    have lft := (R.fst_graph z i).mpr (R.left_pair i j).symm
    have rgt := (R.snd_graph z j).mpr (R.right_pair i j).symm
    exact ⟨z,lft,rgt,(h z.val).mpr ⟨(H.numbers _).mp z.property,
      i.val,(H.numbers _).mp i.property,j.val,(H.numbers _).mp j.property,
      (d i).val.val,x,(d j).val.val,y,(P.left z i).mpr lft,(P.right z j).mpr rgt,
      (list _ _ x).mpr rfl,(list _ _ y).mpr rfl,t⟩⟩


/-- All applications are at an old endpoint strictly above ω. The
first real object, the order on its enumeration, is constructed here. -/
theorem indexed [Nonempty U] (A : Frame V (fun _ => True)) (P : Projections V)
    (hc : Graph.HC (part V)) (lo : γ H < E) (hi : E < a H) :
    ∃ (g : Old V) (d : Num V ≃ Set.Iic E) (l : U), Lists H g.val d ∧ RealObj V l ∧
      ∀ i j, Sentence.decode (Tests V) (Reduct.read V l) i j ↔ (d i).val < (d j).val := by
  obtain ⟨g,d,b⟩ := head_bijection H hc lo hi
  obtain ⟨l,hl,m⟩ := orderCode A P hi (g := g.val) (d := d) b
  exact ⟨g,d,l,b,hl,m⟩

variable {k r i : ℕ} {exhaust : Bool}

def Edges (H : HeadData V)
    (S : letI := numOrder H; InternalHull.Syntax (Num V) (Axis H) k (r+1))
    (R : InternalHull.Rel k (r+1) (Axis H)) : Prop :=
  letI := numOrder H
  ∀ E, γ H < E → E < a H → ∀ (g : Old V) (d : Num V ≃ Set.Iic E) (l : U),
    Lists H g.val d → RealObj V l →
    (∀ i j, Sentence.decode (Tests V) (Reduct.read V l) i j ↔ (d i).val < (d j).val) →
    ∃ e : U, RealObj V e ∧
      ∃ D : Sentence.Data (Sentence.language (Tests V) k (r+1)
        (Reduct.read V l) (Reduct.read V e)),
      ∃ h : InternalHull.Reading S R D E, h.e = d

structure Input (H : HeadData V) (k r : ℕ) where
  tests : Projections V
  S : letI := numOrder H; InternalHull.Syntax (Num V) (Axis H) k (r+1)
  R : InternalHull.Rel k (r+1) (Axis H)
  search : letI := numOrder H; Chart.Searches (chart H) S R
  edges : Edges H S R

theorem localData [Nonempty U] (M : Model exhaust i V) (A : Frame V (fun _ => True))
    (I : Input M.toHeadData k r) : Nonempty (LocalData M k r) := by
  let H := M.toHeadData
  letI := numOrder H
  refine ⟨{ X := Axis H, a := a H, γ := γ H, below := gamma_lt H, C := chart H,
            S := I.S, R := I.R, search := I.search, displays := ?_ }⟩
  intro E lo hi
  obtain ⟨g,d,l,list,hl,dec⟩ := indexed A I.tests M.hc lo hi
  obtain ⟨e,he,D,h,eq⟩ := I.edges E lo hi g d l list hl dec
  refine ⟨l,e,hl,he,D,h,g.val,?_⟩
  rw [eq]
  exact list

def Build (exhaust : Bool) (i k r : ℕ) : Prop :=
  ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop), Frame V (fun _ => True) →
    ∀ M : Model exhaust i V, Nonempty (Input M.toHeadData k r)

theorem build (h : Build exhaust i k r) : Realized exhaust i k r := by
  intro U _ V A M
  obtain ⟨I⟩ := h V A M
  exact localData M A I

open OneY.PairPTO.Calibration

theorem original
    (old : ∀ n r, Build true n (n+1) r)
    (compile : ∀ n, Stages.Upper outer (theory true n) (n+2)) :
    (∀ n, b (n+2) ≤ woPTO outer (theory true n) ∧
      woPTO outer (theory true n) ≤ b (n+3) ∧
      woPTO outer (theory true n) < omegaType) ∧
      (⨆ n, woPTO outer (theory true n)) = omegaType :=
  bounds (fun n r => build (old n r)) compile

#print axioms orderCode
#print axioms indexed
#print axioms localData
#print axioms original

end OmegaY.PTO.Gap.Thin.Enumeration
