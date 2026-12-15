import OneYTruth.BareGap.Ledger

/-! Read each finite band of a checked endpoint family on a single enumerated interval. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}


open Enumeration
open OneY.PairPTO.ACA.Geo.Mixed (Ledger Response Inc Cheap Start)
variable {W : Ready H A d r} {g : Old V}

def charge (d : ℕ) (i : Fin r) (p : Axis H) : Prices H r :=
  if i.val < d then InternalHull.Price i (toLex fun _ => ↑p) else fixed H i

theorem charge_ok (d : ℕ) (i : Fin r) (p : Axis H) : Permitted d (charge d i p) := by
  unfold charge
  split
  · exact .inl ⟨‹_›,WithTop.coe_ne_top⟩
  exact fixed_ok i (by omega)

theorem charge_fit {p x : Axis H} {i : Fin r} (h : i.val < d → p ≤ x) :
    PTO.Fits (ofLex (charge d i p)).2 x := by
  unfold charge
  split
  · next l =>
    exact ⟨fun _ _ _ => le_rfl,fun _ _ e => (WithTop.coe_injective e) ▸ h l⟩
  exact PTO.high_fits _

theorem charge_lower {p q : Axis H} {i k : Fin r} (h : Cheap d i p k q) :
    charge d i p < charge d k q := by
  rcases h with t|⟨rfl,l,t⟩
  · unfold charge
    split_ifs <;> exact Prod.Lex.lt_iff.mpr (.inl t)
  simp only [charge,if_pos l]
  exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,key_lt.mpr (WithTop.coe_lt_coe.mpr t)⟩)

namespace Ready

variable (W) (e : Num V ≃ Set.Iic W.E)
def L (x y : Num V) := (e x).val < (e y).val
def atom (i : Fin r) (p x y : Num V) :=
  W.rel (charge d i (e p).val) (e x).val (e y).val

theorem lower {i : Fin r} {p q x y : Num V}
    (h : i.val < d → p = q ∨ W.L e p q) (t : W.atom e i q x y) : W.atom e i p x y := by
  by_cases l : i.val < d
  · rcases h l with rfl|lt
    · exact t
    have b := (W.rows.shape t).2.2
    simp only [charge,if_pos l] at b
    exact W.rows.weaken t (charge_lower (.inr ⟨rfl,l,lt⟩)).le (charge_ok _ _ _)
      (charge_fit fun _ => lt.le.trans (b.2 0 _ rfl))
  simp only [atom,charge,if_neg l] at t ⊢
  exact t

theorem def_atom (list : Lists H g.val e) (i : Fin r) {p x y : X → Num V}
    (hp : Calc H Γ p) (hx : Calc H Γ x) (hy : Calc H Γ y) :
    Def V Γ (fun w => W.atom e i (p w) (x w) (y w)) := by
  have q := GOneRead.point W.hi list hp
  have a := GOneRead.point W.hi list hx
  have b := GOneRead.point W.hi list hy
  have bd (z : Num V) := (e z).property.trans_lt W.hi
  unfold atom charge
  split_ifs
  · exact W.read _ (Map.refl Γ) i
      ⟨fun w _ z l => (WithTop.coe_injective l) ▸ bd (p w),fun _ => q⟩ a b (fun _ => bd _)
  exact W.read _ (Map.refl Γ) i
    ⟨fun _ _ _ l => (WithTop.coe_ne_top l.symm).elim,fun _ => Eval.constAxis _⟩ a b
    (fun _ => bd _)

theorem induct (list : Lists H g.val e) : Induct (Reals V) (W.L e) := by
  rintro Y ⟨u,_,rfl⟩ step i
  by_contra no
  let fail := fun z : U => ∃ j : Num V, Graph.Entry V g.val j.val z ∧ ¬Mem V j.val u
  have d : Def V {id} fail := by
    refine Def.existsNum H ?_
    intro X Γ π m j a
    exact (Def.entry (Term.const _) a (m.term (show Term {id} (id : U → U) from .inl rfl))).and
      (Def.mem a (Term.const _)).neg
  obtain ⟨p,b,env,ctx,sem⟩ := d
  obtain ⟨q,l,f,σ,w,m⟩ := Def.unary (V := V) b env ctx H.height
  obtain ⟨s,law⟩ := Canonical.separate H _ l f σ
  rw [w] at law
  have iff (z : U) : Mem V z s ↔ Mem V z H.height ∧ fail z :=
    (law z).trans (and_congr Iff.rfl ((m z).trans (sem z)))
  have bd (x) := (e x).property.trans_lt W.hi
  have have_bad (j) (h : ¬Reduct.read V u j) : Mem V (e j).val.val s :=
    (iff _).mpr ⟨bd j,j,(list j _ (bd j)).mpr rfl,h⟩
  obtain ⟨z,hz,min⟩ := regular H s ⟨_,have_bad i no⟩
  obtain ⟨a,j,b,n⟩ := (iff _).mp hz
  obtain ⟨v,d,rfl⟩ := ((chart H).old _).mp a
  have eq := (list _ _ d).mp b
  apply n
  apply step j
  intro k less
  by_contra h
  have t := (show (e k).val < (e j).val from less).trans_eq eq
  exact min _ t (have_bad k h)

end Ready
#print axioms Ready.induct

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
