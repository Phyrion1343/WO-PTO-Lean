import OneYTruth.Gap.HistSort
import OneYTruth.Gap.SetTreePhase

/-! Clock images are injective on the actual ordinals of the old part.
An elementary recursion is presented as a uniform formula with the
current time and payload as its only parameters. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef.Hist
open Function Reduct NameCode Uniform
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
variable {k : ℕ} {B : Base}

abbrev Body (k : ℕ) :=
  ∀ B : Base, At k B → Obj B → (At k B → Obj B → Prop) → Prop

def Elementary (F : Body k) :=
  ∀ {X : Base → Type} {Γ : Ctx X} {p : Arr X (At k)} {z : Var X},
    Moment Γ p → Term Γ z →
      Def Γ (fun B x (J : Oracle (k+2) B) =>
        F B (p B x) (z B x) (fun i => J (mark B i)))

theorem mark_injective (B : Base) : Injective (mark (k:=k) B) := by
  letI := numOrder B.H
  intro i j e
  apply ((tick_strict (k:=k+1) B.H (strictMono_id : StrictMono (@id (O B.H)))).comp
    (compressed_strict B.H)).injective
  apply ofLex.injective
  funext a
  exact obj_inj B.H (congrFun e a)

abbrev Inputs (k : ℕ) (B : Base) := Obj B × (Fin (k+2) → Obj B)
def args (k : ℕ) (i : ℕ) : Var (Inputs k) :=
  fun _ x => if h : i < k+2 then x.2 ⟨i,h⟩ else x.1

def tagged (F : Body k) (B : Base) (x : Inputs k B) (J : Oracle (k+2) B) :=
  ∃ p : At k B, mark B p = x.2 ∧ F B p x.1 (fun i => J (mark B i))

theorem Elementary.tag {F : Body k} (h : Elementary F) :
    Def (Set.range (args k)) (tagged F) := by
  have data : Term (Set.range (args k)) (fun _ x => x.1) := by
    refine ⟨k+2,?_⟩
    funext B x; simp [args]
  have key (i : Fin (k+2)) : Term (Set.range (args k)) (fun _ x => x.2 i) := by
    refine ⟨i.val,?_⟩
    funext B x; simp only [args,dif_pos i.isLt]
  unfold tagged
  apply Def.exMoment
  intro Y Δ π m p a
  refine Def.and (Def.pure ?_) (h a (m data))
  refine (OldDef.Def.finite (p:=fun i B y => mark B (p B y) i = (π B y).2 i)
    (fun i => (a.tick i).eq (m (key i)).graph)).congr ?_
  exact fun _ _ => funext_iff.symm

theorem Elementary.code {F : Body k} (h : Elementary F) :
    ∃ q : Code (k+2), ∃ e : ℕ → ℕ, (∀ i, e i < k+3) ∧
      ∀ B x J, q.eval J (fun i => args k (e i) B x) ↔ tagged F B x J := by
  classical
  obtain ⟨q,v,d,t⟩ := h.tag
  have a (i : ℕ) : ∃ j, j < k+3 ∧ (q.used i → args k j = v i) := by
    by_cases l : q.used i
    · obtain ⟨j,r⟩ := d i l
      by_cases b : j < k+2
      · exact ⟨j,by omega,fun _ => r⟩
      refine ⟨k+2,by omega,fun _ => Eq.trans ?_ r⟩
      funext B x; simp [args,b]
    exact ⟨0,by omega,fun u => False.elim (l u)⟩
  choose e w r using a
  refine ⟨q,e,w,fun B x J => Iff.trans ?_ (t B x J)⟩
  exact q.same J fun i l => congrFun (congrFun (r i l) B) x

#print axioms Elementary.code
end OmegaY.PTO.Gap.Thin.HeadClock.OldDef.Hist
