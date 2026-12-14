import OneYTruth.Gap.AuxDef

/-! Binding any one of the three sorts, and extracting one-coordinate
and mixed-coordinate definitions for separation and bounding. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}

variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}


section

variable [Nonempty N]

theorem unpackN {P : X → N → Prop} (p : Def B Γ.n (fun x => P x.1 x.2)) :
    ∃ (p : F K r m) (n : ℕ → X → N) (s : ℕ → X → R) (o : ℕ → X → O),
      (∀ i, Term Γ.num (n i)) ∧ (∀ i, Term Γ.real (s i)) ∧ (∀ i, Term Γ.ord (o i)) ∧
      ∀ x y, B.holds {(env n s o x) with num := update (fun i => n i x) 0 y} p ↔ P x y := by
  obtain ⟨p,a,b,c,l,u,v,t⟩ := p
  let z := Classical.arbitrary N
  obtain ⟨d,w,h,r⟩ := Term.bind l z
  let σ : Names := ⟨d,id,id⟩
  refine ⟨p.rename σ,w,(fun i x => b i (x,z)),(fun i x => c i (x,z)),
    h,(fun i => ((u i).pull z).1),(fun i => ((v i).pull z).1),fun x y => ?_⟩
  rw [F.rename_spec]
  refine Iff.trans (Match.holds _ _ ?_) (t (x,y))
  exact ⟨fun i _ => (r i x y).symm,
    fun i _ => (((u i).pull z).2 x y).symm,
    fun i _ => (((v i).pull z).2 x y).symm⟩

theorem exN {P : X → N → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.num y → Def B Δ (fun u => P (π u) (y u))) :
    Def B Γ (fun x => ∃ y, P x y) := by
  obtain ⟨q,a,b,c,l,g,r,t⟩ := unpackN (P:=P) (p _ (Map.n Γ) Prod.snd (.inl (.inl rfl)))
  exact ⟨F.ex .num 0 q,a,b,c,l,g,r,fun x => (F.ex_num _ _ _ _).trans (exists_congr (t x))⟩

theorem allN {P : X → N → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.num y → Def B Δ (fun u => P (π u) (y u))) :
    Def B Γ (fun x => ∀ y, P x y) :=
  (exN (P:=fun x y => ¬P x y) (fun π h y l => (p π h y l).neg)).neg.congr fun _ => by simp

end


section

variable [Nonempty R]

theorem unpackR {P : X → R → Prop} (p : Def B Γ.s (fun x => P x.1 x.2)) :
    ∃ (p : F K r m) (n : ℕ → X → N) (s : ℕ → X → R) (o : ℕ → X → O),
      (∀ i, Term Γ.num (n i)) ∧ (∀ i, Term Γ.real (s i)) ∧ (∀ i, Term Γ.ord (o i)) ∧
      ∀ x y, B.holds {(env n s o x) with real := update (fun i => s i x) 0 y} p ↔ P x y := by
  obtain ⟨p,a,b,c,l,u,v,t⟩ := p
  let z := Classical.arbitrary R
  obtain ⟨d,w,h,r⟩ := Term.bind u z
  let σ : Names := ⟨id,d,id⟩
  refine ⟨p.rename σ,(fun i x => a i (x,z)),w,(fun i x => c i (x,z)),
    (fun i => ((l i).pull z).1),h,(fun i => ((v i).pull z).1),fun x y => ?_⟩
  rw [F.rename_spec]
  refine Iff.trans (Match.holds _ _ ?_) (t (x,y))
  exact ⟨fun i _ => (((l i).pull z).2 x y).symm,
    fun i _ => (r i x y).symm,
    fun i _ => (((v i).pull z).2 x y).symm⟩

theorem exR {P : X → R → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.real y → Def B Δ (fun u => P (π u) (y u))) :
    Def B Γ (fun x => ∃ y, P x y) := by
  obtain ⟨q,a,b,c,l,g,r,t⟩ := unpackR (P:=P) (p _ (Map.s Γ) Prod.snd (.inl (.inl rfl)))
  exact ⟨F.ex .set 0 q,a,b,c,l,g,r,fun x => (F.ex_set _ _ _ _).trans (exists_congr (t x))⟩

theorem allR {P : X → R → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.real y → Def B Δ (fun u => P (π u) (y u))) :
    Def B Γ (fun x => ∀ y, P x y) :=
  (exR (P:=fun x y => ¬P x y) (fun π h y l => (p π h y l).neg)).neg.congr fun _ => by simp

end


section

variable [Nonempty O]

theorem unpackO {P : X → O → Prop} (p : Def B Γ.o (fun x => P x.1 x.2)) :
    ∃ (p : F K r m) (n : ℕ → X → N) (s : ℕ → X → R) (o : ℕ → X → O),
      (∀ i, Term Γ.num (n i)) ∧ (∀ i, Term Γ.real (s i)) ∧ (∀ i, Term Γ.ord (o i)) ∧
      ∀ x y, B.holds {(env n s o x) with ord := update (fun i => o i x) 0 y} p ↔ P x y := by
  obtain ⟨p,a,b,c,l,u,v,t⟩ := p
  let z := Classical.arbitrary O
  obtain ⟨d,w,h,r⟩ := Term.bind v z
  let σ : Names := ⟨id,id,d⟩
  refine ⟨p.rename σ,(fun i x => a i (x,z)),(fun i x => b i (x,z)),w,
    (fun i => ((l i).pull z).1),(fun i => ((u i).pull z).1),h,fun x y => ?_⟩
  rw [F.rename_spec]
  refine Iff.trans (Match.holds _ _ ?_) (t (x,y))
  exact ⟨fun i _ => (((l i).pull z).2 x y).symm,
    fun i _ => (((u i).pull z).2 x y).symm,
    fun i _ => (r i x y).symm⟩

theorem exO {P : X → O → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.ord y → Def B Δ (fun u => P (π u) (y u))) :
    Def B Γ (fun x => ∃ y, P x y) := by
  obtain ⟨q,a,b,c,l,g,r,t⟩ := unpackO (P:=P) (p _ (Map.o Γ) Prod.snd (.inl (.inl rfl)))
  exact ⟨F.ex .ord 0 q,a,b,c,l,g,r,fun x => (F.ex_ord _ _ _ _).trans (exists_congr (t x))⟩

theorem allO {P : X → O → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.ord y → Def B Δ (fun u => P (π u) (y u))) :
    Def B Γ (fun x => ∀ y, P x y) :=
  (exO (P:=fun x y => ¬P x y) (fun π h y l => (p π h y l).neg)).neg.congr fun _ => by simp

end

#print axioms exO
#print axioms unpackN
end OmegaY.PTO.Gap.Aux
