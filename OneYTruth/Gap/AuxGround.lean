import OneYTruth.Gap.AuxBind
import OneYTruth.Gap.SetTreeBackground

/-! The bridge between three-sorted definability and the two-sorted
diagram coding. Quantification over a real is insensitive to the
choice of its name when reading a second-order formula. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}

/-- The class construction uses numerical equality and expanded
comprehension only. In particular it does not require ordinal bounding. -/
structure Plain (B : Frame K r m N R O) [LinearOrder O] : Prop where
  n : ∀ x y, B.eqN x y ↔ x = y
  comp (v : Val N R O) (x X : ℕ) (p : F K r m) : ¬p.free .set X →
    B.sets (fun n => B.holds {v with num := update v.num x n} p)

instance {S : Signature K r m} [LinearOrder O] : CoeOut (Good B S) (Plain B) :=
  ⟨fun h => ⟨h.n,h.comp⟩⟩

variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

def asReal (B : Frame K r m N R O) (x : R) : SetTree.R B.sets :=
  ⟨B.read x,B.admits x⟩

theorem asReal_surj (B : Frame K r m N R O) : Surjective (asReal B) := by
  rintro ⟨p,r,h⟩
  exact ⟨r,Subtype.ext h⟩

def ground (B : Frame K r m N R O) (Γ : Ctx N R O X) : SetTree.Ctx B.sets X :=
  ⟨Γ.num,{f | ∃ g, Term Γ.real g ∧ asReal B ∘ g = f}⟩

theorem visible {f : X → R} (B : Frame K r m N R O) (v : Term Γ.real f) :
    Term (ground B Γ).real (asReal B ∘ f) := .inl ⟨_,v,rfl⟩

theorem recover {f : X → SetTree.R B.sets} (v : Term (ground B Γ).real f) :
    ∃ g, Term Γ.real g ∧ asReal B ∘ g = f := by
  rcases v with h|⟨a,h⟩
  · exact h
  obtain ⟨r,rfl⟩ := asReal_surj B a
  exact ⟨_,Term.const r,funext fun x => (h x).symm⟩

theorem Map.ground (a : Map Δ Γ π) (B : Frame K r m N R O) :
    SetTree.Map (Aux.ground B Δ) (Aux.ground B Γ) π := by
  refine ⟨fun t => a.num t,?_⟩
  intro f t
  obtain ⟨r,u,rfl⟩ := recover t
  exact visible B (a.real u)

variable {A : SetTree.Arithmetic B.test B.sets} [LinearOrder O] (h : Plain B)
include h in
theorem arithmetic [Nonempty O] (p : SetTree.Def A (ground B Γ) P) : Def B Γ P := by
  obtain ⟨q,n,a,l,m,e⟩ := p
  choose f t v using fun i => recover (m i)
  let o := Classical.arbitrary O
  refine ⟨F.numbers q,n,f,fun _ _ => o,l,t,fun _ => Term.const _,fun x => ?_⟩
  rw [B.numbers h.n]
  have eq : (fun i => B.read (f i x)) = (fun i => (a i x).val) := by
    funext i
    rw [← v i]
    rfl
  exact Iff.trans (by rw [← eq]; rfl) (e x)

def Ctx.sub (Γ : Ctx N R O X) (P : X → Prop) : Ctx N R O {x // P x} :=
  ⟨SetTree.restrict Γ.num P,SetTree.restrict Γ.real P,SetTree.restrict Γ.ord P⟩

omit [LinearOrder O] in
theorem Map.sub (Γ : Ctx N R O X) (P : X → Prop) : Map (Γ.sub P) Γ Subtype.val :=
  ⟨fun h => h.sub P,fun h => h.sub P,fun h => h.sub P⟩

omit [LinearOrder O] in
theorem Def.guard {Q : {x // P x} → Prop} (d : Def B Γ P)
    (q : Def B (Γ.sub P) Q) : Def B Γ (fun x => ∃ h : P x, Q ⟨x,h⟩) := by
  obtain ⟨p,n,a,b,l,u,v,t⟩ := q
  choose m f e using fun i => SetTree.Term.unsub (s:=Γ.num) (P:=P) (l i)
  choose r j g using fun i => SetTree.Term.unsub (s:=Γ.real) (P:=P) (u i)
  choose s z w using fun i => SetTree.Term.unsub (s:=Γ.ord) (P:=P) (v i)
  have a₀ : Def B Γ (fun x => B.holds (env m r s x) p) := ⟨p,m,r,s,f,j,z,fun _ => Iff.rfl⟩
  refine (d.and a₀).congr fun x => ?_
  have eq (h : P x) : B.holds (env m r s x) p ↔ Q ⟨x,h⟩ :=
    (Match.holds _ _ ⟨fun i _ => (e i ⟨x,h⟩).symm,fun i _ => (g i ⟨x,h⟩).symm,
      fun i _ => (w i ⟨x,h⟩).symm⟩).trans (t ⟨x,h⟩)
  exact ⟨fun ⟨h,z⟩ => ⟨h,(eq _).mp z⟩,fun ⟨h,z⟩ => ⟨h,(eq _).mpr z⟩⟩

def empty (N R O : Type) : Ctx N R O Unit := ⟨∅,∅,∅⟩
omit [LinearOrder O] in
theorem Map.empty (Γ : Ctx N R O X) : Map Γ (Aux.empty N R O) (fun _ => ()) := by
  refine ⟨?_,?_,?_⟩ <;> rintro a (z|⟨u,v⟩)
  all_goals first | exact False.elim z | exact .inr ⟨u,fun _ => v _⟩

include h in
theorem close [Nonempty N] {P : N → Prop}
    (p : ∀ {X : Type} {Γ : Ctx N R O X} (u : X → N), Term Γ.num u → Def B Γ (P ∘ u)) :
    B.sets P := by
  obtain ⟨q,n,a,b,_,_,_,e⟩ := unpackN (P:=fun _ y => P y)
    (Γ:=(empty N R O)) (p _ (.inl (.inl rfl)))
  obtain ⟨i,_,f⟩ := q.fresh .set 0
  have eq : (fun y => B.holds {(env n a b ()) with num := update (fun i => n i ()) 0 y} q) = P :=
    funext fun y => propext (e () y)
  exact eq ▸ h.comp (env n a b ()) 0 i q f

#print axioms arithmetic
#print axioms close
end OmegaY.PTO.Gap.Aux
