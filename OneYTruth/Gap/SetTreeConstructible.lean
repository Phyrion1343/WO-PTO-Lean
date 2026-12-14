import OneYTruth.Gap.SetTreeHCCollapse
import OneYTruth.Gap.Theory

/-!
# Constructibility of the hereditarily countable head

For each head object, a countable transitive support is included in
an internally countable Skolem class. Its collapse fixes the support
and reflects the existence of level histories. The reflected histories
are absolute for the full head.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


variable {i j x y z u v d t r c : Obj A}

theorem reflect_hc (h : HC x) :
    ∃ b, HC b ∧ mem x b ∧ Core (fun z => mem z b) ∧
      Cert (fun z => mem z b) ∧ Complete (fun z => mem z b) := by
  have s := (Small.singleton h.inside).or (Small.singleton (omega_L A))
  obtain ⟨a,_,tr,small,u⟩ := envelope s (by
    rintro x (rfl|rfl)
    · exact h
    exact omega_hc A)
  have w := u _ (.inr rfl)
  have p := ((Requests.stable_extensional A).and (Requests.stable_saturated A)).and
    ((Requests.stable_reflect A cert_matrix).and (Requests.stable_reflect A complete_matrix))
  obtain ⟨M,⟨l⟩,m,⟨e,v⟩,f,g⟩ := Requests.stable_small p small
    (fun i => tr _ w _ ((numbers _ _).mpr ⟨i,rfl⟩))
  obtain ⟨b,hb,⟨C⟩⟩ := l.collapse
  have k := C.fixes tr m
  have ωb := k _ w
  have c := C.core v ωb
  let σ : ℕ → Subtype (@L _ W D A) := fun _ => ⟨_,omega_L A⟩
  let ρ : ℕ → {x : Obj A // mem x b} := fun _ => ⟨_,C.right ωb⟩
  have cert := (cert_real c ρ).mp ((f b C e _ _ (fun _ => ωb)).mp
    ((cert_real (core_L _) σ).mpr (cert_L _)))
  have complete := (complete_real c ρ).mp ((g b C e _ _ (fun _ => ωb)).mp
    ((complete_real (core_L _) σ).mpr (complete_L _)))
  exact ⟨b,hb,C.right (k _ (u _ (.inl rfl))),c,cert,complete⟩

theorem cert_hc (A : Arithmetic W D) : Cert (@HC _ W D A) := by
  intro i h o
  obtain ⟨_,k,m,_,f,_⟩ := reflect_hc h
  obtain ⟨g,a,u,v,w⟩ := f _ m o
  exact ⟨_,_,k.down u,k.down v,w⟩

theorem complete_hc (A : Arithmetic W D) : Complete (@HC _ W D A) := by
  intro x h
  obtain ⟨_,k,m,_,_,g⟩ := reflect_hc h
  obtain ⟨i,f,a,u,v,w,t,n⟩ := g _ m
  exact ⟨_,_,_,k.down u,k.down v,k.down w,t,n⟩

theorem constructible (A : Arithmetic W D) : Constructible checks (Restrict (@HC _ W D A)) := by
  intro x
  obtain ⟨i,g,a,u,v,w,t,n⟩ := complete_hc A _ x.property
  refine ⟨⟨_,u⟩,⟨_,v⟩,⟨_,w⟩,?_,n⟩
  rw [local_exact]
  exact ((core_hc A).history_absolute _ _ _).mpr t

theorem hc_iff_stage :
    HC x ↔ ∃ i a d t, Stage i a d t ∧ HC i ∧ mem x a := by
  constructor
  · intro h
    obtain ⟨i,g,a,u,_,_,t,n⟩ := complete_hc A _ h
    obtain ⟨_,_,k⟩ := t.2.2.2.2
    exact ⟨_,_,_,_,⟨_,_,_,t,k⟩,u,n⟩
  rintro ⟨i,a,d,t,s,u,m⟩
  obtain ⟨_,_,_,h,k⟩ := cert_hc A _ u s.ord
  obtain ⟨_,_,e⟩ := k.2.2.2.2
  obtain ⟨rfl,_,_⟩ := s.unique ⟨_,_,_,k,e⟩
  exact h.down m

theorem stage_hc (s : Stage i a d t) (h : HC i) : HC a ∧ HC d ∧ HC t := by
  obtain ⟨g,_,k,l,p⟩ := cert_hc A _ h s.ord
  obtain ⟨_,_,q⟩ := p.2.2.2.2
  obtain ⟨rfl,rfl,rfl⟩ := s.unique ⟨_,_,_,p,q⟩
  have split {x y : Obj A} (h : HC (pair x y)) : HC x ∧ HC y := by
    have b := h.down ((mem_double _ _ _).mpr (.inr rfl))
    exact ⟨b.down ((mem_double _ _ _).mpr (.inl rfl)),b.down ((mem_double _ _ _).mpr (.inr rfl))⟩
  exact ⟨l,split (split (split (k.down (row.mp q))).2).2⟩

#print axioms constructible
#print axioms hc_iff_stage
#print axioms stage_hc

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
