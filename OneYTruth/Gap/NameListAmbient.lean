import OneYTruth.Gap.NameListDef

/-! Instantiating the pure fixed tests in any concrete environment.
The variable scope is the preimage of the visible ambient terms. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameCode
open Reduct Function OldDef
attribute [local instance] indexOrder
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
  {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {π : Arr Y X}


section Specialization
variable {B : Base} {S : Type} {Ω : Set (S → B.U)} {e : S → X B}

def scope (B : Base) (Ω : Set (S → B.U)) (e : S → X B) : Ctx X :=
  {u | BoundedDef.Term Ω (fun x => (u B (e x)).val)}

theorem applyAt {P : Pred X} (p : Def (scope B Ω e) P) :
    BoundedDef.Def B.V Ω (fun s => P B (e s)) :=
  p.ambient B e (fun _ h => h)

end Specialization

variable {S : Type} {Ω : Set (S → U)} {i j : S → Index H k}
  {a b f g : S → Old V} {n : S → Num V}

theorem lt_ambient (p : Input H Ω i) (q : Input H Ω j) :
    BoundedDef.Def V Ω (fun x => i x < j x) := by
  let X := fun B => Ix k B × Ix k B
  let Δ := scope (X:=X) ⟨U,V,H⟩ Ω (fun x => (i x,j x))
  have l : Stage Δ (fun _ x => x.1) := ⟨p.first,p.rest⟩
  have r : Stage Δ (fun _ x => x.2) := ⟨q.first,q.rest⟩
  exact applyAt (l.lt r)

theorem pack_ambient (p : Input H Ω i)
    (v : BoundedDef.Term Ω (fun x => (a x).val))
    (t : BoundedDef.Term Ω (fun x => (b x).val)) :
    BoundedDef.Def V Ω (fun x => pack H (i x,a x) = b x) := by
  let X := fun B => Sym k B × Obj B
  let Δ := scope (X:=X) ⟨U,V,H⟩ Ω (fun x => ((i x,a x),b x))
  have l : Letter Δ (fun _ x => x.1) := ⟨⟨p.first,p.rest⟩,v⟩
  have r : Term Δ (fun _ x => x.2) := t
  exact applyAt (l.graph.eq r.graph)

theorem read_ambient (p : Input H Ω i)
    (v : BoundedDef.Term Ω (fun x => (a x).val))
    (l : BoundedDef.Term Ω (fun x => (n x).val))
    (t : BoundedDef.Term Ω (fun x => (g x).val)) :
    BoundedDef.Def V Ω (fun x => Read H (g x) (n x) (i x,a x)) := by
  let X := fun B => Sym k B × Number B × Obj B
  let Δ := scope (X:=X) ⟨U,V,H⟩ Ω (fun x => ((i x,a x),n x,g x))
  have s : Letter Δ (fun _ x => x.1) := ⟨⟨p.first,p.rest⟩,v⟩
  exact applyAt (read (X:=X) (Γ:=Δ) (g:=fun _ x => x.2.2) (n:=fun _ x => x.2.1) t l s)

theorem push_ambient (p : Input H Ω i)
    (v : BoundedDef.Term Ω (fun x => (a x).val))
    (l : BoundedDef.Term Ω (fun x => (n x).val))
    (t : BoundedDef.Term Ω (fun x => (g x).val))
    (q : BoundedDef.Term Ω (fun x => (f x).val)) :
    BoundedDef.Def V Ω (fun x => Push H (g x) (n x) (i x,a x) (f x)) := by
  let X := fun B => Sym k B × Number B × Obj B × Obj B
  let Δ := scope (X:=X) ⟨U,V,H⟩ Ω (fun x => ((i x,a x),n x,g x,f x))
  have s : Letter Δ (fun _ x => x.1) := ⟨⟨p.first,p.rest⟩,v⟩
  exact applyAt (push (X:=X) (Γ:=Δ) (g:=fun _ x => x.2.2.1) (n:=fun _ x => x.2.1) (f:=fun _ x => x.2.2.2) t l s q)

theorem list_ambient (p : Input H Ω i)
    (l : BoundedDef.Term Ω (fun x => (n x).val))
    (t : BoundedDef.Term Ω (fun x => (g x).val)) :
    BoundedDef.Def V Ω (fun x => ListOf H (i x) (n x) (g x)) := by
  let X := fun B => Ix k B × Number B × Obj B
  let Δ := scope (X:=X) ⟨U,V,H⟩ Ω (fun x => (i x,n x,g x))
  have s : Stage Δ (fun _ x => x.1) := ⟨p.first,p.rest⟩
  exact applyAt (list (X:=X) (Γ:=Δ) (g:=fun _ x => x.2.2) (n:=fun _ x => x.2.1) s l t)

#print axioms list_ambient
#print axioms read_ambient
end OmegaY.PTO.Gap.Thin.HeadClock.NameCode
