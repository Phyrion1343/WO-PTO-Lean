import OneYTruth.Gap.EarlyHead

/-!
# First appearance of an old object

Every old set appears at a least successor stage. The search runs over
the old ordinals by bounded separation and regularity in the ambient
model. The resulting internal rank strictly decreases along every
membership edge, also when the external membership graph is ill-founded.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullTriangle HullCatalog
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  (H : HeadData V) (vl : Constructible Truth.checks (part V))

theorem early_nest {i j : O H} (l : i ≤ j) {x : Old V}
    (m : Mem (part V) x (Early H vl i)) : Mem (part V) x (Early H vl j) := by
  rcases l.lt_or_eq with u|rfl
  · obtain ⟨d,t,c,g,b,h,r⟩ := early_spec H vl j
    have s := h.2.2.2.1 _ _ _ _ r
    obtain ⟨a,v,w,p⟩ := h.2.2.1 (obj H i) (.inl (s.1.down h.1 u))
    obtain ⟨L,D⟩ := PacketTower.family H (transfer H h)
    have q := ((window H).record _ _ _ _ _).mp p
    have z := ((window H).record _ _ _ _ _).mp r
    rw [early_eq H vl (i:=i) (a:=a) (d:=v) (t:=w) ⟨c,g,b,h,p⟩] at m
    change Mem V x.val ((window H).e a) at m
    change Mem V x.val ((window H).e (Early H vl j))
    rw [D.unique q] at m
    rw [D.unique z]
    exact D.nested H _ _ u (D.run.2.2.2.1 _ _ _ _ z).1 _ m
  exact m

theorem early_members {i : O H} {x y : Old V} (m : Mem (part V) x (EarlyNext H vl i))
    (n : Mem (part V) y x) : Mem (part V) y (Early H vl i) := by
  obtain ⟨_,_,_,f⟩ := early_defines H vl i
  obtain ⟨_,_,_,d⟩ := f.1 _ m
  exact ((d y).mp n).1

theorem early_empty (i : O H) : Mem (part V) (obj H (zero H)) (EarlyNext H vl i) := by
  obtain ⟨d,t,r,f⟩ := early_defines H vl i
  let B := window H
  have q := (B.row_absolute H _ _ _).mp r
  have l := (B.def_absolute H _ _ _ _).mp f
  obtain ⟨v,n,w,u,b⟩ := Truth.start q
  obtain ⟨k,c,hk⟩ := Truth.finite_succ H b
  obtain ⟨e,p,m⟩ := Truth.represent H q (.neg (.eq 0 0)) k hk (fun _ => n)
    (fun _ => (c _).mpr (.inr rfl))
  obtain ⟨g,z,s⟩ := l.2 e v ⟨w,n,k,u,c,p⟩
  have eq : g = B.e (obj H (zero H)) := by
    apply Check.ext H
    intro x
    refine iff_of_false ?_ ((B.vacant _).mp (empty H) x)
    intro h
    obtain ⟨hx,j,hj,append,hit⟩ := (s x).mp h
    have no := (m _ hj (Truth.push_length H q hj u c append) (fun _ => ⟨x,hx⟩)
      (fun _ => (append.entry H u).mpr (.inr ⟨rfl,rfl⟩))).mp hit
    exact no rfl
  exact (B.mem _ _).mpr (eq ▸ z)

theorem early_cover (x : Old V) : ∃ i, Mem (part V) x (Early H vl i) := by
  obtain ⟨c,g,b,h,m⟩ := vl x
  rw [Truth.local_exact] at h
  obtain ⟨d,t,r⟩ := h.2.2.2.2
  refine ⟨asOrd H c h.1,?_⟩
  rwa [early_eq H vl (i := asOrd H c h.1) (a:=b) (d:=d) (t:=t) ⟨c,g,b,h,r⟩]

theorem early_mem_def {i : X → O H} {x : X → Old V}
    (l : Term Γ (fun z => mark (i z))) (w : Term Γ (fun z => (x z).val)) :
    Def V Γ (fun z => Mem (part V) (x z) (Early H vl (i z))) := by
  have d : Def V Γ (fun z => ∃ a, Early H vl (i z) = a ∧ Mem (part V) (x z) a) := by
    refine exOld H ?_
    intro Y Δ π r a v
    exact (early_def H vl (i := i ∘ π) (r.term l) v).and (mem_old_def (r.term w) v)
  exact d.congr fun _ => by simp

theorem early_earliest (x : Old V) :
    ∃ i, Mem (part V) x (EarlyNext H vl i) ∧ ¬Mem (part V) x (Early H vl i) := by
  have defn : Def V {mark} (fun i : O H => Mem (part V) x (Early H vl i)) :=
    early_mem_def H vl (i := id) (.inl rfl) (Term.const x.val)
  obtain ⟨i,m,min⟩ := least_ord defn (early_cover H vl x)
  obtain ⟨d,t,c,g,b,h,r⟩ := early_spec H vl i
  obtain ⟨_,_,_,vac,lim,_⟩ := h.2.2.2.1 _ _ _ _ r
  by_cases e : Levels.Vacant (part V) (obj H i)
  · exact (vac e _ m).elim
  by_cases p : ∃ j, Levels.Before (part V) j (obj H i)
  · obtain ⟨j,w⟩ := p
    obtain ⟨k,l,rfl⟩ := (old_mem H j i).mp w.1
    have eq : next H k = i := le_antisymm (next_le H l) (le_of_not_gt (fun q => by
      rcases w.2 (obj H (next H k)) q with a|a
      · exact (lt_next H k).not_gt a
      exact (lt_next H k).ne (obj_inj H a).symm))
    refine ⟨k,?_,min _ l⟩
    rwa [EarlyNext,eq]
  obtain ⟨j,u,a,v,t,q,z⟩ := (lim ⟨e,p⟩ _).mp m
  obtain ⟨k,l,rfl⟩ := (old_mem H j i).mp u
  apply (min k l).elim
  rwa [early_eq H vl (i:=k) (a:=a) (d:=v) (t:=t) ⟨c,g,b,h,q⟩]

#print axioms early_empty
#print axioms early_earliest

noncomputable def earlyBirth (x : Old V) : O H := (early_earliest H vl x).choose

theorem earlyBirth_spec (x : Old V) :
    Mem (part V) x (EarlyNext H vl (earlyBirth H vl x)) ∧
      ¬Mem (part V) x (Early H vl (earlyBirth H vl x)) :=
  (early_earliest H vl x).choose_spec

theorem early_iff (x : Old V) (i : O H) :
    Mem (part V) x (Early H vl i) ↔ earlyBirth H vl x < i := by
  obtain ⟨p,q⟩ := earlyBirth_spec H vl x
  exact ⟨fun m => lt_of_not_ge fun l => q (early_nest H vl l m),
    fun l => early_nest H vl (next_le H l) p⟩

theorem earlyNext_iff (x : Old V) (i : O H) :
    Mem (part V) x (EarlyNext H vl i) ↔ earlyBirth H vl x ≤ i :=
  (early_iff H vl x _).trans (lt_next_iff H _ _)

theorem earlyBirth_iff (x : Old V) (i : O H) :
    earlyBirth H vl x = i ↔
      Mem (part V) x (EarlyNext H vl i) ∧ ¬ Mem (part V) x (Early H vl i) := by
  rw [earlyNext_iff,early_iff,not_lt,le_antisymm_iff]

theorem early_unique (x : Old V) :
    ∃! i, Mem (part V) x (EarlyNext H vl i) ∧ ¬ Mem (part V) x (Early H vl i) :=
  ⟨_,earlyBirth_spec H vl x,fun i h => ((earlyBirth_iff H vl x i).mpr h).symm⟩

theorem earlyBirth_mem {x y : Old V} (h : Mem (part V) x y) :
    earlyBirth H vl x < earlyBirth H vl y :=
  (early_iff H vl _ _).mp (early_members H vl (earlyBirth_spec H vl y).1 h)

theorem earlyBirth_def {i : X → O H} {x : X → Old V}
    (w : Term Γ (fun z => (x z).val)) (l : Term Γ (fun z => mark (i z))) :
    Def V Γ (fun z => earlyBirth H vl (x z) = i z) := by
  have d : Def V Γ (fun z => ∃ a, EarlyNext H vl (i z) = a ∧ Mem (part V) (x z) a) := by
    refine exOld H ?_
    intro Y Δ π r a v
    exact (earlyNext_def H vl (i := i ∘ π) (r.term l) v).and (mem_old_def (r.term w) v)
  exact (d.and (early_mem_def H vl (i := i) l w).neg).congr fun _ => by
    rw [earlyBirth_iff]; simp

#print axioms earlyBirth_def
#print axioms earlyBirth_mem

end OmegaY.PTO.Gap.Thin.HeadClock
