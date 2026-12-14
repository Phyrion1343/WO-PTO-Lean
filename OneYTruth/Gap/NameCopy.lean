import OneYTruth.Gap.NameNoEnum

/-!
# Identifying the height of the old part

A represented isomorphism between the old parts agrees on every
ordinal with the address map, by the first bounded disagreement.
This also transports V=L, choice and hereditary countability.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef OneY.PairPTO.ACA.Second Formula Function
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} {G : HeadData T} {Γ : Set (X → U)} {C : Coding H T} {k : ℕ}

structure Copy (C : Coding H T) (_G : HeadData T) where
  e : Old V ≃ Old T
  mem : ∀ x y, Mem (part V) x y ↔ Mem (part T) (e x) (e y)
  read : ∀ {X : Type} {Γ : Set (X → U)} (a : X → Old V),
    Term Γ (fun x => (a x).val) → C.Computed Γ (fun x => (e (a x)).val)

theorem equivalent {p : Formula} (m : Matrix false p)
    (e : U ≃ W) (h : ∀ x y, Mem V x y ↔ Mem T (e x) (e y)) (σ : ℕ → U) :
    EdgeCode.Sat V p σ ↔ EdgeCode.Sat T p (e ∘ σ) := by
  induction m generalizing σ with
  | eq i j => exact e.injective.eq_iff.symm
  | mem => exact h _ _
  | neg _ ih => exact not_congr (ih _)
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | exists' _ _ _ ih =>
    rw [EdgeCode.Sat,Real,EdgeCode.Sat,Real,← e.exists_congr_right]
    exact exists_congr fun x => by rw [← comp_update]; exact ih _
  | bd i j _ _ ih =>
    rw [EdgeCode.Sat,bounded,Real,EdgeCode.Sat,Real,← e.exists_congr_right]
    exact exists_congr fun x => by rw [← comp_update]; exact and_congr (h _ _) (ih _)

namespace Copy
variable (D : Copy C G)
include D

theorem vl (h : Constructible Truth.checks (part V)) :
    Constructible Truth.checks (part T) := by
  have m : Matrix false (constructible Truth.checks) :=
    Val.all_matrix _ (Val.ex_matrix _ (Val.ex_matrix _ (Val.ex_matrix _
      (.both (Levels.Syntax.history_matrix _) (.mem _ _)))))
  exact (constructible_real Truth.checks).mp
    ((equivalent m D.e D.mem (fun _ => NatPlus.wObj H)).mp ((constructible_real _).mpr h))

theorem ac (h : Graph.Choice (part V)) : Graph.Choice (part T) := by
  have m : Matrix false choiceAx := Val.all_matrix _ (Val.imp_matrix
    (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (Val.ex_matrix _ (.mem _ _))))
    (Val.ex_matrix _ (.both (Val.onDomain_matrix _ _) (Val.all_matrix _
      (Val.all_matrix _ (Val.imp_matrix (Val.entry_matrix _ _ _) (.mem _ _)))))))
  exact choiceAx_real.mp
    ((equivalent m D.e D.mem (fun _ => NatPlus.wObj H)).mp (choiceAx_real.mpr h))

theorem hc (h : Graph.HC (part V)) (w : (D.e (NatPlus.wObj H)).val = G.omega) :
    Graph.HC (part T) := by
  intro z hz a non
  obtain rfl : z = D.e (NatPlus.wObj H) := Subtype.ext (((G.nameOmega _).mp hz).trans w.symm)
  obtain ⟨x,rfl⟩ := D.e.surjective a
  obtain ⟨y,m⟩ := non
  obtain ⟨u,rfl⟩ := D.e.surjective y
  obtain ⟨g,t⟩ := h (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) _ ⟨_,(D.mem u x).mpr m⟩
  have b : Matrix false (surj 0 1 2) :=
    .both (Val.onDomain_matrix _ _) (Val.all_matrix _
      (Val.iff_matrix (.mem _ _) (Val.ex_matrix _ (Val.entry_matrix _ _ _))))
  let σ := fun i : ℕ => if i = 0 then g else if i = 1 then NatPlus.wObj H else x
  exact ⟨_,(surj_real 0 1 2).mp ((equivalent b D.e D.mem σ).mp ((surj_real 0 1 2).mpr t))⟩

end Copy

noncomputable def baseDigit (H : HeadData V) (k : ℕ) (x : O H) :=
  setLast H (beginIndex H k) x

theorem base_lt (H : HeadData V) (k : ℕ) : StrictMono (baseDigit H k) :=
  fun _ _ h => set_lt H h

theorem base_below (H : HeadData V) {x : O H} {j : Index H k} (m : j < baseDigit H k x) :
    ∃ y, y < x ∧ j = baseDigit H k y := by
  rcases compare H m with p|⟨p,l⟩
  · have t := p (last H j) (zero H)
    have b : setLast H (baseDigit H k x) (zero H) = beginIndex H k := by
      apply ofLex.injective
      refine Prod.ext rfl (ofLex.injective ?_)
      funext i
      by_cases e : i = Fin.last k <;> simp [baseDigit,setLast,beginIndex,e]
    rw [set_self,b] at t
    exact ((begin_le H j).not_gt t).elim
  rw [baseDigit,last_set] at l
  refine ⟨_,l,?_⟩
  have t := p (last H j)
  rw [set_self] at t
  refine t.trans ?_
  apply ofLex.injective
  refine Prod.ext rfl (ofLex.injective ?_)
  funext i
  by_cases e : i = Fin.last k <;> simp [baseDigit,setLast,beginIndex,e]

variable {Y F J N : Type}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
namespace Model
variable (M : Model H k S P)

theorem base_read (q : Query S C) {Z : Type} {Δ : Set (Z → U)} {i : Z → O H}
    (t : Term Δ (fun z => digit H (i z))) :
    C.Computed Δ (fun z => M.idx (baseDigit H k (i z))) := by
  apply M.ord_query q
  refine ⟨Term.const _,?_⟩
  intro j
  by_cases h : j = Fin.last k
  · simp only [baseDigit,setLast,ofLex_toLex,if_pos h]
    exact t
  simp only [baseDigit,setLast,ofLex_toLex,if_neg h]
  exact Term.const _

theorem agree (q : Query S C) (D : Copy C M.head) (i : O H) :
    M.idx (baseDigit H k i) = (D.e (obj H i)).val := by
  let Q := fun x => M.idx (baseDigit H k x) ≠ (D.e (obj H x)).val
  have d : Def V {digit H} Q :=
    ((M.base_read q (Δ := {digit H}) (i := id) (.inl rfl)).eq (D.read (obj H) (.inl rfl))).neg
  by_contra h
  obtain ⟨x,n,b⟩ := choose_min H (digit_bound H) d ⟨i,h⟩
  have prev (y) (l : y < x) : M.idx (baseDigit H k y) = (D.e (obj H y)).val :=
    not_not.mp (b _ l)
  apply n
  apply Canonical.ext M.head
  intro z
  rw [M.below]
  constructor
  · rintro ⟨j,m,rfl⟩
    obtain ⟨y,l,rfl⟩ := base_below H m
    rw [prev y l]
    exact (D.mem _ _).mp l
  intro m
  obtain ⟨u,v⟩ := D.e.surjective ⟨z,M.head.closed (D.e (obj H x)).property m⟩
  have e : (D.e u).val = z := congrArg Subtype.val v
  subst z
  obtain ⟨y,l,rfl⟩ := (old_mem H _ _).mp ((D.mem u _).mpr m)
  exact ⟨_,base_lt H k l,prev _ l⟩

theorem heights_iff (q : Query S C) (D : Copy C M.head) (z : S.Obj) :
    Mem P z M.head.height ↔ ∃ i, M.idx (baseDigit H k i) = z := by
  have m : Matrix false (Thin.Index.ordinal 0) := Thin.Index.Pure.ordinal_matrix 0
  have t (a : Old V) : Mem V a.val H.height ↔ Mem P (D.e a).val M.head.height := by
    rw [H.height_iff,M.head.height_iff]
    exact (Thin.Index.ordinal_real 0).symm.trans
      ((equivalent m D.e D.mem (fun _ => a)).trans (Thin.Index.ordinal_real 0))
  constructor
  · intro h
    let w : Old P := ⟨z,((M.head.ordinals _).mp h).1⟩
    obtain ⟨x,e⟩ := D.e.surjective w
    have a : Mem V x.val H.height := (t x).mpr (e.symm ▸ (show Mem P w.val M.head.height from h))
    exact ⟨asOrd H x ((H.height_iff x).mp a),(M.agree q D _).trans (congrArg Subtype.val e)⟩
  rintro ⟨i,rfl⟩
  rw [M.agree q D]
  exact (t _).mp i.property

theorem present_copy (q : Query S C) (D : Copy C M.head)
    (gen : ∀ i, ∃ R, M.Generation i R ∧ C.Binary R)
    (vl : Constructible Truth.checks (part V)) (ac : Graph.Choice (part V))
    (hc : Graph.HC (part V)) (no : ¬∃ f, Graph.Surj V f H.omega H.height)
    (layouts : M.Layouts) : Nonempty (Thin.Model true k P) := by
  have old (x) : Mem P (M.idx (baseDigit H k x)) M.head.height :=
    (M.heights_iff q D _).mpr ⟨x,rfl⟩
  obtain ⟨digits⟩ := M.digits q old
  have w : (D.e (NatPlus.wObj H)).val = M.head.omega :=
    (M.agree q D (HeadClock.omega H)).symm.trans M.omega
  exact M.present q gen old (D.vl vl) (D.ac ac) (D.hc hc w) (M.noEnum q digits no) layouts

#print axioms heights_iff
#print axioms present_copy
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
