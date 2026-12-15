import OneYTruth.BareGap.Signal

/-! Transport of positive and negative contracts. The negative case uses the reverse direction of the full-link test. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}

theorem present_map (p : Present w x a) (e : World.Embed T.B.W w c u f)
    (s : w.Site x) (h : x < c) : Present u (f x) (f ∘ a) :=
  fun j => ⟨e.ord _ (p j).1 ((p j).2.trans h),
    e.less (World.ordinal (p j).1).mem s.mem h (p j).2⟩

theorem mode_map (p : M.present w x) (e : World.Embed T.B.W w c u f)
    (s : w.Site x) (h : x < c) : (M.map f).present u (f x) := by
  cases M with
  | outer => trivial
  | localAt i a =>
    have l : Present w c a := fun j => ⟨(p.1 j).1,(p.1 j).2.trans h⟩
    exact ⟨present_map p.1 e s h,(e.ordered l).mpr p.2⟩

theorem physical_map (h : T.Physical w x t) (e : World.Embed T.B.W w c u f)
    (s : w.Site x) (l : x < c) : T.Physical u (f x) (t.map f) := by
  have lo (y) (hy : w.Site y) := e.less hy.mem s.mem l
  cases t with
  | imp | all => exact ⟨mode_map h.1 e s l,e.prior s l h.2⟩
  | unit | empty => trivial
  | member => exact Real.live_map e h l.le lo
  | query i k a =>
    have before : Present w c k := fun j => ⟨(h.1 j).1,(h.1 j).2.trans l⟩
    refine ⟨present_map h.1 e s l,(e.ordered before).mpr h.2.1,
      fun j => Real.live_map e (h.2.2.1 j) l.le lo,?_⟩
    intro j
    obtain ⟨p,q⟩ := h.2.2.2 j
    exact ⟨e.ord _ p (q.trans l),lo _ (World.ordinal p) q⟩

theorem fee_map (h : T.Physical w x t) (e : World.Embed T.B.W w w.b u f) :
    fee u d (t.map f) = (fee w d t).move f ∧ (fee w d t).In w.points := by
  have slot {a} (m : a ∈ w.ord) := e.slots _ m (w.below _ (World.ordinal m).mem)
  cases t with
  | query i k =>
    have a := (h.1 0).1
    exact ⟨by simp only [fee,Tag.map,Grade.move,comp_apply,slot a],w.active _ a _⟩
  | imp M | all M =>
    cases M with
    | outer => exact ⟨rfl,trivial⟩
    | localAt i k =>
      have a := (h.1.1 0).1
      exact ⟨by simp only [fee,Tag.map,rate,Mode.map,Grade.move,comp_apply,slot a],w.active _ a _⟩
  | _ => exact ⟨rfl,trivial⟩

theorem reg_map (h : T.Registered w t) (e : World.Embed T.B.W w w.b u f) :
    T.Registered u (t.map f) := by
  cases t with
  | query => exact e.ord _ h (w.below _ (World.ordinal h).mem)
  | _ => trivial

theorem supports (h : T.Physical w x t) (s : Same t t') : T.Physical w x t' := by
  cases s with
  | atom => exact h
  | imp a | all a =>
    refine ⟨h.1,?_⟩
    intro b k l
    rw [← a b k l]
    exact h.2 _ _ l

variable [WellFoundedLT (Dot (r+1) m)]

theorem Holds.cast (h : T.Holds w d t) (s : Same t t') : T.Holds w d t' := by
  have en : T.Enabled w t ↔ T.Enabled w t' := by cases s <;> rfl
  have r : T.Registered w t ↔ T.Registered w t' := by cases s <;> rfl
  refine ⟨by rw [← level_eq s]; exact h.1,r.mp h.2.1,fun a => en.mp (h.2.2.1 a),?_⟩
  intro b
  obtain ⟨x,y,p,k,a,v,f⟩ := h.2.2.2 (en.mpr b)
  exact ⟨x,y,supports p s,by rw [← fee_eq s]; exact k,a,v.trans s,f⟩

theorem Holds.map (h : T.Holds w d t) (e : Rich w w.b u f)
    (en : T.Enabled u (t.map f) ↔ T.Enabled w t)
    (z : ∀ x, w.Site x → (fee w d t).In w.points → (fee w d t).Paid (cap D+4) x w.b →
      ((fee w d t).move f).Paid (cap D+4) (f x) u.b) : T.Holds u d (t.map f) := by
  refine ⟨by rw [level_map]; exact h.1,reg_map h.2.1 e.toEmbed,fun b => en.mpr (h.2.2.1 b),?_⟩
  intro b
  obtain ⟨x,y,p,k,a,v,g⟩ := h.2.2.2 (en.mp b)
  obtain ⟨l,s⟩ := fee_map (d:=d) p e.toEmbed
  exact ⟨_,e.sites _ y k.lt,physical_map p e.toEmbed y k.lt,l.symm ▸ z x y s k,
    _,v.map f,g.transport y k.lt e⟩

theorem carry (e : Flow w u f price) (h : T.Holds w d t)
    (l : (fee w d t).Before price) (en : T.Enabled u (t.map f) ↔ T.Enabled w t) :
    T.Holds u d (t.map f) :=
  h.map e.toRich en fun _ s k => e.ends _ l k _ s.mem

theorem transport (e : Flow w u f price) (h : T.Holds w false t)
    (l : (fee w false t).Before price) : T.Holds u false (t.map f) := by
  apply carry e h l
  cases t with
  | query i a b =>
    refine e.armed (l:=i) (a:=a 0) h.2.1 ?_
    cases price with
    | top => trivial
    | lit => contradiction
    | pin j y => exact Or.imp_right (fun h => ⟨h.1,h.2.le⟩) l
  | _ => rfl

theorem positive (e : Flow w u f price) (h : T.Holds w true t)
    (l : (fee w true t).Before price) (en : T.Enabled u (t.map f)) :
    T.Holds u true (t.map f) :=
  carry e h l (iff_of_true en (h.2.2.1 rfl))

theorem transfer (e : Flow w u f (.top i)) (h : T.Holds w d t)
    (l : (fee w d t).Before (.top i)) : T.Holds u d (t.map f) := by
  apply carry e h l
  cases t with
  | query z a => exact e.armed (l:=z) (a:=a 0) h.2.1 trivial
  | _ => rfl

theorem all (e : Flow w u f (.top i)) (h : T.Holds w d t) (l : cap D ≤ i) :
    T.Holds u d (t.map f) :=
  transfer e h (fee_bound w d h.1 (j:=i+1) (by omega))

end Kit

end OmegaY.PTO.Gap.Comp.Plane
