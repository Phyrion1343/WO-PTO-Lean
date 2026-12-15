import OneYTruth.BareGap.Depth
import OneYTruth.BareGap.Reserve

/-! Use the last band to pay the public, finite part of a derivation. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

structure Base (r N m : ℕ) where
  p : Dot (r+1) m
  E : Dot (r+1) m
  sep : Dot (r+1) m
  first : sep < p
  start : Bar r N p E
  room : 3 ≤ N

variable (B : Base r N m)

theorem key_eq {X : Type} (q t : Key 0 X) : q = t := funext fun i => Fin.elim0 i

def Base.W : Bands 0 N (Dot (r+1) m) where
  R j _ x y := j < N ∧ Bar r j x y
  p := B.p
  E := B.E
  lt := B.start.lt
  valid := by
    intro i q x y h
    exact ⟨h.1,key_eq (high 0 _) q ▸ high_fits x,h.2.lt⟩
  weaken := fun h _ _ => h
  initial := fun _ h => ⟨h,B.start.less h.le⟩
  reflect := by
    intro n f c i q u hf low e
    let s := Finset.univ.image f
    have mem (a) : f a ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have bound : ∀ x ∈ s, x < u := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      exact low a
    obtain ⟨g,h,last,_⟩ := bar_copy N bound e.2
    refine ⟨g ∘ f,fun a b l => h.mono (mem a) (mem b) (hf l),
      fun a => h.below _ (mem a),fun a l => h.fixed _ (mem a) (hf l),?_,?_⟩
    · exact fun j _ a z v => ⟨v.1,h.num _ j v.1 _ (mem a) _ (mem z) v.2⟩
    intro j t a l v
    rcases l with l|⟨_,l⟩
    · exact ⟨v.1,last _ j v.1 (.inr ⟨rfl,l⟩) _ (mem a) v.2⟩
    exact (l.ne (key_eq _ _)).elim

theorem Base.strong : Strong B.W := by
  constructor
  · intro i q t j x y h l _
    rcases l with l|⟨_,l⟩
    · exact ⟨l.trans h.1,h.2.less l.le⟩
    exact (l.ne (key_eq _ _)).elim
  intro i q x y z h g
  exact ⟨h.1,h.2.trans g.2⟩

abbrev Base.State (L : ℕ) := World L (Dot (r+1) m) B.sep

end OmegaY.PTO.Gap.Comp.Plane
