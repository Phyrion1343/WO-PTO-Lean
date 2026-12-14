import OneYTruth.Gap.Heap

/-!
# Reindexing stored data along order embeddings

This lets us forget the decomposition of a live heap into two copies.
-/
namespace OmegaY.PTO.Gap.Heap
open OmegaY.Keys
universe u v w t
variable {K L r n N : ℕ} {X : Type u} [LinearOrder X] {W : Bands K r X}
  {f : Fin n → X} {H : Store K L n}

def Cell.rename (a : Cell K L (Fin n)) (ι : Fin n → Fin N) := a.place ι

omit [LinearOrder X] in
theorem Cell.reindex (a : Cell K L (Fin n)) (ι : Fin n → Fin N) (F : Fin N → X) :
    (a.place ι).place F = a.place (F ∘ ι) := by
  have key (l : Link K (Fin n)) : (l.map ι).map F = l.map (F ∘ ι) := by
    simp only [Link.map, Option.map_map, Function.comp_apply]
  simp only [Cell.place,NameTy.atNames,NameTy.rename_comp,List.map_map,
    Function.comp_def,key]

structure Local (W : Bands K r X) (F : Fin N → X) (z : Fin N) (a : Cell K L (Fin N)) : Prop where
  prior : a.ty.Prior z
  names : ∀ y, y ∈ a.names → y < z
  blocks : ∀ t, t ∈ a.blocks → ∀ y, t y < z
  links : ∀ l, l ∈ a.env → W.R l.band (eval l.key F) (F l.src) (F z)

theorem prior_place (T : NameTy K (Fin n) (OBlock L (Fin n))) {z : Fin n}
    (pr : T.Prior z) (ι : Fin n → Fin N) (si : StrictMono ι) :
    (T.atNames ι).Prior (ι z) := by
  have one (a : NRef (Fin n)) (p : a.Supports (· < z)) :
      (a.map ι).Supports (· < ι z) := by
    cases a with
    | bound => trivial
    | free x => exact si (show x < z from p)
  have all (a : NRef (OBlock L (Fin n))) (p : a.Supports (fun t => ∀ y, t y < z)) :
      (a.map (fun t => ι ∘ t)).Supports (fun t => ∀ y, t y < ι z) := by
    cases a with
    | bound => trivial
    | free x => exact fun y => si (p y)
  unfold NameTy.Prior at pr ⊢
  unfold NameTy.atNames
  induction T <;> simp only [NameTy.Supports,NameTy.rename] at *
  case predicate =>
    refine ⟨fun j => all _ (pr.1 j),?_,?_⟩
    · intro a h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact one x (pr.2.1 x hx)
    · intro a h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact all x (pr.2.2 x hx)
  case atStage _ _ ih => exact ⟨fun j => all _ (pr.1 j),ih pr.2⟩
  case imp _ _ ih ik => exact ⟨ih pr.1,ik pr.2⟩
  all_goals first
    | trivial
    | exact one _ pr
    | exact ⟨all _ pr.1,all _ pr.2⟩
    | solve_by_elim

theorem Valid.lift_cell (s : Valid W H f) (ι : Fin n → Fin N) (si : StrictMono ι)
    (F : Fin N → X) (eq : ∀ z, F (ι z) = f z) (z : Fin n) :
    Local W F (ι z) ((H z).place ι) := by
  refine ⟨prior_place _ (s.prior z) ι si,?_,?_,?_⟩
  · intro y h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact si (s.names _ _ ha)
  · intro t h y
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact si (s.blocks _ _ ha y)
  · intro l h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    change W.R a.band (eval (relabel a.key ι) F) (F (ι a.src)) (F (ι z))
    rw [eq,eq,eval_relabel_of_labels _ _ _ _ eq]
    exact s.links z a ha

end OmegaY.PTO.Gap.Heap
