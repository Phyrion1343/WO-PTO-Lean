import OneYTruth.OmegaPTO.FairEmbedKeys

/-! Extending a diagram embedding by genuine band reflection. -/
namespace OmegaY.PTO.Fair
open Keys

universe u
variable {X : Type u} [LinearOrder X] {K r n i c b : Nat} {q : Key K Nat}
  {f : Nat → X} {A : Facts K} {W : Bands K r X}

theorem Reads.advance (a : Reads W n A f) (good : Good r n A) (pay : A i q c b) :
    ∃ f', Reads W (n+(b-c)) (fire A i q c b) f' ∧
      ∀ x, f' (old c b x) = f x := by
  obtain ⟨ir,fit,cb,bn⟩ := good.valid pay
  have fs : StrictMono (fun j : Fin b => f j.val) := fun x y xy =>
    a.inc xy (y.isLt.trans bn)
  have bd : ∀ j : Fin b, f j.val < f b := fun j => a.inc j.isLt bn
  obtain ⟨g,gs,gb,fix,inn,ends⟩ := W.reflect _ ⟨c,cb⟩ fs bd (a.facts pay)
  let f' := extend f g c
  have keep (x : Nat) : f' (old c b x) = f x := extend_old cb fix
  have init : (fun j : Fin b => f' j.val) = g := funext fun j => extend_new j.isLt
  have inc : Inc (n+(b-c)) f' := a.inc.extend cb gs gb
  have holds {j t x y} (pos : Base A i q c b j t x y) :
      W.R j (mapKey f' t) (f' x) (f' y) := by
    cases pos with
    | @retain x y t e =>
      have eq : mapKey f' (mapKey (old c b) t) = mapKey f t := by
        funext v
        cases w : t v <;> simp [mapKey,w,keep]
      rw [eq,keep,keep]
      exact a.facts e
    | @internal x y t e yb =>
      obtain ⟨_,h,xy,_⟩ := good.valid e
      have xb := xy.trans yb
      obtain ⟨s,v⟩ := explicit_key (X:=X) h xb
      have pre := a.facts e
      rw [← v f] at pre
      have post := inn j s ⟨x,xb⟩ ⟨y,yb⟩ pre
      rw [← init] at post
      rw [← v f']
      exact post
    | @endpoint x t e earlier =>
      obtain ⟨_,h,xb,_⟩ := good.valid e
      obtain ⟨s,v⟩ := explicit_key (X:=X) h xb
      have pre := a.facts e
      rw [← v f] at pre
      have low : Earlier j (eval s (fun i => f i.val)) i (mapKey f q) := by
        rw [v f]
        exact earlier.imp_right fun z => ⟨z.1,a.inc.lt fit (cb.trans bn) z.2⟩
      have post := ends j s ⟨x,xb⟩ low pre
      rw [← init] at post
      rw [← v f',keep]
      exact post
  refine ⟨f',⟨inc,?_⟩,keep⟩
  rintro j v x y ⟨h,t,pos,l⟩
  have basefit : Fits t x := by
    cases pos with
    | retain e => exact (fits_map_iff (old_strict _ _)).mpr (good.valid e).2.1
    | internal e _ => exact (good.valid e).2.1
    | endpoint e _ => exact (good.valid e).2.1
  have valid := (good.fire pay).valid (i := j) (x := x) (y := y) (q := t)
    ⟨basefit,t,pos,le_rfl⟩
  have xn := valid.2.2.1.trans valid.2.2.2
  exact W.weaken (holds pos) (inc.fits h xn) (inc.le basefit xn l)

end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.Reads.advance

