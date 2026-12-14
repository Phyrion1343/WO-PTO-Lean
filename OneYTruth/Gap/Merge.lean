import OneYTruth.Gap.Reindex
import OneYTruth.Gap.Resume

/-!
# Serialising a shared heap

After two cuts, the old and new stores must again be representable by a
single sorted finite store. We enumerate the union of their supports,
reindex every stored pointer, and verify the resulting table. A subsequent
cut can use the very same single-store reflection lemma.
-/
namespace OmegaY.PTO.Gap.Heap
open OmegaY.Keys
universe u
variable {K L n N r i : ℕ} {X : Type u} [LinearOrder X] {W : Bands K r X}
  {H : Store K L n} {f g : Fin n → X} {c : Fin n} {b : X}

structure Merge (W : Bands K r X) (H : Store K L n) (f g : Fin n → X)
    (T : Store K L N) (p : Fin N → X) : Prop where
  valid : Valid W T p
  exactRead : ∀ x v, Read H f g x v ↔ ∃ z, p z = x ∧ (T z).place p = v

theorem Overlay.merge (o : Overlay W H f g c) :
    ∃ (N : ℕ) (T : Store K L N) (p : Fin N → X), Merge W H f g T p := by
  classical
  let s := Finset.univ.image f ∪ Finset.univ.image g
  let e := s.orderIsoOfFin rfl
  let p := fun z => (e z).val
  have sm : StrictMono p := fun _ _ l => e.strictMono l
  have fm (a) : f a ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have gm (a) : g a ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have fromOne (h : Fin n → X) (ok : Valid W H h) (mem : ∀ a, h a ∈ s)
      (get : ∀ a, Read H f g (h a) ((H a).place h))
      (z : Fin s.card) (a : Fin n) (hz : h a = p z) :
      ∃ v, Local W p z v ∧ Read H f g (p z) (v.place p) := by
    let ι := fun a => e.symm ⟨h a,mem a⟩
    have eq (a) : p (ι a) = h a := by simp [p,ι]
    have inc : StrictMono ι := by
      intro y w l
      apply sm.lt_iff_lt.mp
      rw [eq,eq]
      exact ok.mono l
    have idz : ι a = z := sm.injective ((eq a).trans hz)
    refine ⟨(H a).place ι,idz ▸ ok.lift_cell ι inc p eq a,?_⟩
    rw [Cell.reindex,show p ∘ ι = h from funext eq,← hz]
    exact get a
  have cell (z : Fin s.card) : ∃ v, Local W p z v ∧ Read H f g (p z) (v.place p) := by
    have mem : p z ∈ s := (e z).property
    rcases Finset.mem_union.mp mem with l|l
    · obtain ⟨a,_,hz⟩ := Finset.mem_image.mp l
      exact fromOne f o.first fm (fun a => Or.inl ⟨a,rfl,rfl⟩) z a hz
    · obtain ⟨a,_,hz⟩ := Finset.mem_image.mp l
      exact fromOne g o.second gm (fun a => Or.inr ⟨a,rfl,rfl⟩) z a hz
  choose T localOk yes using cell
  refine ⟨s.card,T,p,⟨sm,fun z => (localOk z).prior,fun z => (localOk z).names,
    fun z => (localOk z).blocks,fun z => (localOk z).links⟩,?_⟩
  intro x v
  constructor
  · intro read
    have mem : x ∈ s := by
      rcases read with ⟨a,rfl,_⟩|⟨a,rfl,_⟩
      · exact fm a
      · exact gm a
    let z := e.symm ⟨x,mem⟩
    have eq : p z = x := by simp [z,p]
    exact ⟨z,eq,o.unique (yes z) (eq.symm ▸ read)⟩
  · rintro ⟨z,rfl,rfl⟩
    exact yes z

variable {T : Store K L N} {p : Fin N → X}

theorem Merge.below (h : Merge W H f g T p)
    (fb : ∀ z, f z < b) (gb : ∀ z, g z < b) (z : Fin N) : p z < b := by
  rcases (h.exactRead _ _).mpr ⟨z,rfl,rfl⟩ with ⟨a,e,_⟩|⟨a,e,_⟩
  · exact e ▸ fb a
  · exact e ▸ gb a

theorem Merge.tickets (h : Merge W H f g T p) (x : ℕ) :
    (∃ z, (T z).op = .external x) ↔ ∃ a, (H a).op = .external x := by
  rw [← answers H f g]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,_,(h.exactRead _ _).mpr ⟨z,rfl,rfl⟩,hz⟩
  · rintro ⟨y,v,r,e⟩
    obtain ⟨z,_,rfl⟩ := (h.exactRead _ _).mp r
    exact ⟨z,e⟩

/-- Recover address maps and *all* incoming permissions relative to the
new single table, including keys drawn from either component. -/
theorem Merge.left (h : Merge W H f g T p) (sf : StrictMono f) :
    ∃ ι : Fin n → Fin N, StrictMono ι ∧ (∀ z, p (ι z) = f z) ∧
      (∀ z, (T (ι z)).place p = (H z).place f) ∧
      ∀ t : Template K n, eval (relabel t ι) p = eval t f := by
  have get (a) := (h.exactRead _ _).mp (Or.inl ⟨a,rfl,rfl⟩)
  choose ι ids vals using get
  refine ⟨ι,?_,ids,vals,fun t => eval_relabel_of_labels _ _ _ _ ids⟩
  intro z w l
  apply h.valid.mono.lt_iff_lt.mp
  rw [ids,ids]
  exact sf l

theorem Merge.flip (h : Merge W H f g T p) : Merge W H g f T p :=
  ⟨h.valid, fun x v => or_comm.trans (h.exactRead x v)⟩

/-- An ordinary call after a shared overlay. Either copy can supply the
receiver. Both environments are copied together. In particular all live,
cheap references from the *other* copy get back to the receiver. -/
theorem Overlay.call (o : Overlay W H f g c)
    (bd : ∀ z, f z < b) {q : Key K X} {d : Fin n} (pay : W.R i q (f d) b) :
    ∃ (M : ℕ) (S : Store K L M) (p p' : Fin M → X) (y : Fin M) (ι : Fin n → Fin M),
      Merge W H f g S p ∧ (∀ z, p z < b) ∧ p y = f d ∧
      (S y).place p' = (H d).place f ∧
      Reflected W p p' y i q b ∧ Valid W S p' ∧ StrictMono ι ∧
      (∀ z, p (ι z) = g z) ∧ (∀ z, p' z < f d) ∧
      (∀ j (v : Template K n) a, Earlier j (eval v g) i q → W.R j (eval v g) (g a) b →
        W.R j (eval v (p' ∘ ι)) (p' (ι a)) (f d)) ∧
      (∀ x, (∃ z, (S z).op = .external x) ↔ ∃ z, (H z).op = .external x) ∧ f d < b := by
  obtain ⟨M,S,p,h⟩ := o.merge
  have small := h.below bd (fun z => (o.below z).trans (bd c))
  obtain ⟨y,ey,code⟩ := (h.exactRead _ _).mp (Or.inl ⟨d,rfl,rfl⟩)
  obtain ⟨ι,si,ids,_,keys⟩ := h.flip.left o.second.mono
  obtain ⟨p',r⟩ := reflect h.valid.mono small (show W.R i q (p y) b by rw [ey]; exact pay)
  refine ⟨M,S,p,p',y,ι,h,small,ey,(h.valid.freeze y r.fix).trans code,r,h.valid.move r,
    si,ids,fun z => (r.below z).trans_eq ey,?_,h.tickets,bd d⟩
  intro j v a l e
  have back := r.returned j (relabel v ι) (ι a)
  rw [keys,ids,eval_relabel,ey] at back
  exact back l e

end OmegaY.PTO.Gap.Heap
#print axioms OmegaY.PTO.Gap.Heap.Overlay.merge
#print axioms OmegaY.PTO.Gap.Heap.Overlay.call
#print axioms OmegaY.PTO.Gap.Heap.Merge.tickets
