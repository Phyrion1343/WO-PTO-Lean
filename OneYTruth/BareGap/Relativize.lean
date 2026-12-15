import OneYTruth.BareGap.Inside

/-! Relativization to the old model. The three additional constants
are interpreted as classes. Of their possible members only the height
itself needs a separate case outside the old model. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Inside
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Reduct Formula EdgeCode
open BoundedDef (Term up)
open Local (Safe)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → Old V)} {Δ : Set (Y → Old V)}
    {f g : X → U}

def Known (H : HeadData V) (Γ : Set (X → Old V)) (f : X → U) :=
  (∃ l : X → Old V, Term Γ l ∧ f = fun x => (l x).val) ∨
  ∃ z, Safe H z ∧ ¬V 9 z z ∧ f = fun _ => z

theorem outside (H : HeadData V) : ¬V 9 H.height H.height :=
  fun m => Canonical.irreflexive H _ ((H.ordinals _).mpr ⟨m,H.height_ord⟩)

namespace Known

theorem const (Γ : Set (X → Old V)) {z : U} (a : Safe H z) : Known H Γ (fun _ => z) := by
  by_cases h : V 9 z z
  · exact .inl ⟨_,Term.const ⟨z,h⟩,rfl⟩
  exact .inr ⟨z,a,h,rfl⟩

theorem fst (b : Known H Γ f) : Known H (up Γ id) (fun z => f z.1) := by
  rcases b with ⟨l,t,rfl⟩|⟨z,h,n,rfl⟩
  · exact .inl ⟨_,t.fst id,rfl⟩
  exact .inr ⟨z,h,n,rfl⟩

theorem eq (a : Known H Γ f) (b : Known H Γ g) :
    Def (part V) Γ (fun x => f x = g x) := by
  rcases a with ⟨l,t,rfl⟩|⟨u,_,n,rfl⟩ <;> rcases b with ⟨k,p,rfl⟩|⟨v,_,m,rfl⟩
  · exact (Def.eq t p).congr fun _ => Subtype.val_inj.symm
  · exact (Def.const (NatPlus.wObj H) False).congr fun x =>
      iff_of_false id (fun (e : (l x).val = v) => m (e ▸ (l x).property))
  · exact (Def.const (NatPlus.wObj H) False).congr fun x =>
      iff_of_false id (fun (e : u = (k x).val) => n (e.symm ▸ (k x).property))
  exact Def.const (NatPlus.wObj H) _

theorem mem (a : Known H Γ f) (b : Known H Γ g) :
    Def (part V) Γ (fun x => Mem V (f x) (g x)) := by
  rcases a with ⟨l,t,rfl⟩|⟨u,_,n,rfl⟩ <;> rcases b with ⟨k,p,rfl⟩|⟨v,w,m,rfl⟩
  · exact Def.mem t p
  · cases w with
    | old h => exact (m h).elim
    | carrier => exact (Def.const (NatPlus.wObj H) True).congr fun x =>
        iff_of_true trivial ((H.old _).mp (l x).property)
    | height => exact (Def.ordinal t).congr fun x => (H.height_iff _).symm
    | enlarged h =>
      exact (Def.ordinal t).congr fun x => ((H.height_iff _).symm.trans
        ((or_iff_left (show (l x).val ≠ H.height from fun e =>
          outside H (e ▸ (l x).property))).symm.trans (h _).symm))
  · exact (Def.const (NatPlus.wObj H) False).congr fun x =>
      iff_of_false id (fun e => n (H.closed (k x).property e))
  exact Def.const (NatPlus.wObj H) _

theorem child (a : Known H Γ f) {x : X} {z : U} (l : Mem V z (f x)) :
    V 9 z z ∨ z = H.height := by
  rcases a with ⟨k,_,rfl⟩|⟨u,b,_,rfl⟩
  · exact .inl (H.closed (k x).property l)
  cases b with
  | old h => exact .inl (H.closed h l)
  | carrier => exact .inl ((H.old _).mpr l)
  | height => exact .inl ((H.ordinals _).mp l).1
  | enlarged h => exact ((h _).mp l).imp (fun m => ((H.ordinals _).mp m).1) id

end Known

theorem matrix {p : Formula} (m : Matrix true p)
    {σ : X → ℕ → U} (d : ∀ i, Known H Γ (fun x => σ x i)) :
    Def (part V) Γ (fun x => Sat V p (σ x)) := by
  induction m generalizing X with
  | eq i j => exact Known.eq (d i) (d j)
  | mem i j => exact Known.mem (d i) (d j)
  | neg _ ih => exact (ih d).neg
  | both _ _ ih jh => exact (ih d).and (jh d)
  | exists' i q => cases q
  | @bd p i j ne _ ih =>
    let R := fun x z => Mem V z (σ x j) ∧ Sat V p (update (σ x) i z)
    have w : Def (part V) (up Γ id) (fun x => R x.1 x.2.val) := by
      have e : Known H (up Γ id) (fun z => z.2.val) := .inl ⟨_,Term.snd Γ id,rfl⟩
      refine (e.mem (d j).fst).and (ih (σ := fun z : X × Old V => update (σ z.1) i z.2.val) ?_)
      intro l
      by_cases h : l = i
      · simp only [h,update_self]; exact e
      simp only [update_of_ne h]
      exact (d l).fst
    have u : Def (part V) Γ (fun x => R x H.height) := by
      have e := Known.const Γ (H := H) .height
      refine (e.mem (d j)).and (ih (σ := fun x => update (σ x) i H.height) ?_)
      intro l
      by_cases h : l = i
      · simp only [h,update_self]; exact e
      simp only [update_of_ne h]
      exact d l
    simp only [Sat,bounded,Real,bel,update_self,update_of_ne ne.symm]
    refine ((w.ex (NatPlus.wObj H)).or u).congr ?_
    intro x
    change (∃ y : Old V, R x y.val) ∨ R x H.height ↔ ∃ z, R x z
    constructor
    · exact fun b => b.elim (fun ⟨_,h⟩ => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    rintro ⟨z,h⟩
    rcases (d j).child h.1 with l|rfl
    · exact .inl ⟨⟨z,l⟩,h⟩
    exact .inr h

theorem separate {P : U → Prop} (w : Local.Def H {id} P) (a : Old V) :
    ∃ g : Old V, ∀ z, Mem V z g.val ↔ Mem V z a.val ∧ P z := by
  obtain ⟨φ,m,e,d,v⟩ := w
  have b : Def (part V) {id} (fun z : Old V => P z.val) := by
    refine (matrix (H := H) (Γ := {id}) m
      (σ := fun (z : Old V) i => e i z.val) ?_).congr fun z => v _
    intro i
    rcases d i with h|⟨x,l,t⟩
    · rw [show e i = id from h]
      exact .inl ⟨id,.inl rfl,rfl⟩
    simp only [t]
    exact Known.const _ l
  obtain ⟨g,h⟩ := b.separate H.model a
  exact ⟨g,fun z => ⟨fun l => (h ⟨z,H.closed g.property l⟩).mp l,
    fun l => (h ⟨z,H.closed a.property l.1⟩).mpr l⟩⟩

#print axioms separate
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Inside
