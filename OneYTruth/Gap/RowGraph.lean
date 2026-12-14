import OneYTruth.Gap.RowWord

/-! Definable tuple coding for the recursion schedule. -/
namespace OmegaY.PTO.Gap.Thin.RowRec
open Function Reduct BoundedDef RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadBackground (base)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {k r : ℕ} {N : Num V} {Γ : Set (X → U)} {Δ : Set (Y → U)}
noncomputable section

def GraphOf (V : ℕ → U → U → Prop) (Γ : Set (X → U)) (f : X → U) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Set (Y → U)⦄ (π : Y → X), Map Δ Γ π →
    ∀ t, Term Δ t → Def V Δ (fun y => f (π y) = t y)

theorem cons_graph {f g : X → U} (H : HeadData V) (p : Term Γ f) (q : GraphOf V Γ g) :
    GraphOf V Γ (fun x => (base H).pair (f x) (g x)) := by
  intro Y Δ π m t l
  let u := Term.snd (up Δ (id : U → U)) (id : U → U)
  have b := q _ (m.trans ((Map.fst Δ (id : U → U)).trans (Map.fst _ (id : U → U)))) _ u
  have e := PacketTower.exists_mem l (PacketTower.exists_mem (Term.snd _ id)
    ((PacketTower.pair ((l.fst id).fst id) (((p.comp π m).fst id).fst id) u).and b))
  apply e.congr
  intro y
  constructor
  · rintro ⟨_,_,z,_,h,d⟩
    exact (congrArg ((base H).pair _) d).trans ((base H).pair_eq h).symm
  · intro d
    have r : Graph.Pair V (t y) (f (π y)) (g (π y)) := d ▸ (base H).pair_spec _ _
    obtain ⟨s,v,a,b,c⟩ := r
    exact ⟨v,(c _).mpr (.inr rfl),_,(b _).mpr (.inr rfl),⟨s,v,a,b,c⟩,rfl⟩

theorem push_graph {f : X → Axis H} {g : X → U} (p : Point H Γ f) (q : GraphOf V Γ g) :
    GraphOf V Γ (fun x => push H (f x) (g x)) := by
  intro Y Δ π m t l
  apply Eval.useAxis (p.comp π m) (S:=fun z => push H z.2 (g (π z.1)) = t z.1)
  have e : GraphOf V (up Δ Axis.val) (fun z : Y × Axis H => g (π z.1)) :=
    fun _ _ _ n _ u => q _ (m.trans ((Map.fst Δ Axis.val).trans n)) _ u
  exact cons_graph H (g := fun z : Y × Axis H => g (π z.1)) (Term.snd Δ (Axis.val (M:=H))) e id (fun _ r => .inl r) _ (l.fst Axis.val)

theorem pack_graph {f : X → Fin k → Axis H} (h : ∀ i, Point H Γ (fun x => f x i)) :
    GraphOf V Γ (fun x => pack H k (f x)) := by
  induction k with
  | zero => exact fun _ _ _ _ _ l => Def.eq (Term.const _) l
  | succ k ih =>
    exact push_graph (g:=fun x => pack H k (fun i => f x i.succ)) (h 0) (ih (f := fun x i => f x i.succ) fun i => h i.succ)

theorem address_graph {s : X → Index H k r} (w : ℕ → Axis H) (p : Var H Γ s) :
    GraphOf V Γ (fun x => address w (s x)) := by
  refine push_graph (g:=fun x => push H (w (s x).band.val) (pack H k (s x).digits)) p.target ?_
  intro Y Δ π m t l
  refine (p.comp m).split (P:=fun y i =>
    push H (w i.val) (pack H k (s (π y)).digits) = t y) ?_
  intro i
  exact push_graph (g:=fun x => pack H k (s x).digits) (Eval.constAxis (w i.val)) (pack_graph (f:=fun x => (s x).digits) p.digits) π m _ l

end
#print axioms address_graph
end OmegaY.PTO.Gap.Thin.RowRec
