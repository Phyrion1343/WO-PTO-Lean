import OneYTruth.Gap.CompPrice

/-! Labels compare on free names only. This is used when a binder is
instantiated with a new witness and the previous value of the bound
slot is outside the shared prefix of the two environments. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function
variable {K r m k L : ℕ} {X : Type} {f g : X → X}
  {v u z : Store K r m X} {p : F K r m}

def Agree (p : F K r m) (v u : Store K r m X) :=
  ∀ s i, p.free s i → get v s i = get u s i

theorem Agree.refl (p : F K r m) (v : Store K r m X) : Agree p v v :=
  fun _ _ _ => rfl

theorem Agree.symm (h : Agree p v u) : Agree p u v := fun s i l => (h s i l).symm

theorem Agree.trans (h : Agree p v u) (l : Agree p u z) : Agree p v z :=
  fun s i a => (h s i a).trans (l s i a)

theorem Agree.map (h : Agree p v u) (f : X → X) :
    Agree p (Store.map f v) (Store.map f u) := by
  intro s i l
  have eq := congrArg (next f s) (h s i l)
  cases s <;> exact eq

theorem Agree.write {s : Kind} {i : ℕ} (h : Agree (.all s i p) v u)
    (a : Arg (Real K r m X) X s) : Agree p (put v s i a) (put u s i a) := by
  intro t j l
  by_cases e : s = t ∧ j = i
  · obtain ⟨rfl,rfl⟩ := e
    rw [get_put,get_put]
  have eq := h t j ⟨fun d g => e ⟨d.symm,g⟩,l⟩
  cases t <;> cases s <;> simp only [get,put,true_and] at * <;>
    first | exact eq | rw [update_of_ne e,update_of_ne e]; exact eq

inductive Same : Tag K r m X → Tag K r m X → Prop where
  | atom (t) : Same t t
  | imp {M v u p q} : Agree (.imp p q) v u → Same (.imp M v p q) (.imp M u p q)
  | all {M v u s i p} : Agree (.all s i p) v u → Same (.all M v s i p) (.all M u s i p)

namespace Same
variable {t l a : Tag K r m X}

theorem symm (h : Same t l) : Same l t := by
  cases h with
  | atom => exact .atom _
  | imp h => exact .imp h.symm
  | all h => exact .all h.symm

theorem trans (h : Same t l) (b : Same l a) : Same t a := by
  cases h with
  | atom => exact b
  | imp h =>
    cases b with
    | atom => exact .imp h
    | imp b => exact .imp (h.trans b)
  | all h =>
    cases b with
    | atom => exact .all h
    | all b => exact .all (h.trans b)

theorem map (h : Same t l) (f : X → X) : Same (t.map f) (l.map f) := by
  cases h with
  | atom => exact .atom _
  | imp h => exact .imp (h.map f)
  | all h => exact .all (h.map f)

theorem charge [LinearOrder X] {D} (h : Same t l) (T : Setup K r m D X)
    (w : T.State) (d) : T.charge w d t = T.charge w d l := by
  cases h <;> rfl
end Same

variable [LinearOrder X] {M : Mode K r X} {sep : X} {w : World L X sep} {x c : X}

theorem Agree.eval {a : Atom K r m} (h : Agree (.atom a) v u) (M : Mode K r X) :
    evalAtom M v a = evalAtom M u a := by
  have n (i) (p : a.used .num i) : v.num i = u.num i := h .num i p
  have o (i) (p : a.used .ord i) : v.ord i = u.ord i := h .ord i p
  have y (i) (p : a.used .set i) : v.real i = u.real i := h .set i p
  cases a with
  | bot => rfl
  | numEq i j | test _ i j =>
    rw [evalAtom,evalAtom,n i ⟨rfl,.inl rfl⟩,n j ⟨rfl,.inr rfl⟩]
  | mem i j =>
    rw [evalAtom,evalAtom,n i (.inl ⟨rfl,rfl⟩),y j (.inr ⟨rfl,rfl⟩)]
  | same i j | below i j =>
    rw [evalAtom,evalAtom,o i ⟨rfl,.inl rfl⟩,o j ⟨rfl,.inr rfl⟩]
  | legal t =>
    have e : v.ord ∘ t = u.ord ∘ t := funext fun j => o _ ⟨rfl,j,rfl⟩
    rw [evalAtom,evalAtom,e]
  | past s t =>
    have e : v.ord ∘ t = u.ord ∘ t := funext fun j => o _ ⟨rfl,j,.inr rfl⟩
    have g : v.ord ∘ s = u.ord ∘ s := funext fun j => o _ ⟨rfl,j,.inl rfl⟩
    rw [evalAtom,evalAtom,e,g]
  | call i t a =>
    have e : v.ord ∘ t = u.ord ∘ t := funext fun j => o _ (.inl ⟨rfl,j,rfl⟩)
    have z : v.arg a = u.arg a := by
      unfold Val.arg
      congr 1
      · exact funext fun j => n _ (.inr (.inl ⟨rfl,j,rfl⟩))
      · exact funext fun j => y _ (.inr (.inr (.inl ⟨rfl,j,rfl⟩)))
      · exact funext fun j => o _ (.inr (.inr (.inr ⟨rfl,j,rfl⟩)))
    rw [evalAtom,evalAtom,e,z]

theorem Agree.label (h : Agree p v u) (M : Mode K r X) :
    Same (Comp.label M v p) (Comp.label M u p) := by
  cases p with
  | atom a => rw [Comp.label,Comp.label,h.eval M]; exact .atom _
  | imp => exact .imp h
  | all => exact .all h

theorem Prior.fixed (h : Prior w c v p)
    (fix : ∀ x, w.Site x → x < c → f x = x) :
    Agree p (Store.map f v) v := by
  intro s i d
  have l := h _ _ d
  cases s with
  | num => rfl
  | set => exact Real.fixed l fix
  | ord => exact fix _ (World.ordinal l.1) l.2

end OmegaY.PTO.Gap.Comp
