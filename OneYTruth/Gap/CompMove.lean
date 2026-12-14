import OneYTruth.Gap.CompGood

/-! The semantic contract and the physical reference move together. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OmegaY.Keys
variable {K r m D : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {x c : X} {f : X → X}
  {p : F K r m} {v z : Store K r m X} {M : Mode K r X}
  {d : Bool} {t l : Tag K r m X}

theorem Agree.prior (h : Agree p v z) (a : Prior w x v p) : Prior w x z p := by
  intro s i b
  rw [← h s i b]
  exact a s i b

theorem Same.physical (h : Same t l) (a : T.Physical w x t) :
    T.Physical w x l := by
  cases h with
  | atom => exact a
  | imp h | all h => exact ⟨a.1,h.prior a.2⟩

theorem Present.expand {t : Aux.Keys K X} (a : Present w x t) : Present w w.b t :=
  fun i => ⟨(a i).1,w.below _ (World.ordinal (a i).1).mem⟩

theorem Present.map {t : Aux.Keys K X} (a : Present w x t) (e : World.Embed T.W w c u f)
    (s : w.Site x) (l : x < c) : Present u (f x) (f ∘ t) := by
  intro i
  obtain ⟨h,d⟩ := a i
  exact ⟨e.ord _ h (d.trans l),e.less (World.ordinal h).mem s.mem l d⟩

theorem Mode.present.map (a : M.present w x) (e : World.Embed T.W w c u f)
    (s : w.Site x) (l : x < c) : (M.map f).present u (f x) := by
  cases M with
  | outer => trivial
  | localAt i t =>
    have before : Present w c t := fun j => ⟨(a.1 j).1,(a.1 j).2.trans l⟩
    exact ⟨a.1.map e s l,(e.ordered before).mpr a.2⟩

namespace Setup
theorem Physical.map (h : T.Physical w x t) (e : World.Embed T.W w c u f)
    (s : w.Site x) (l : x < c) : T.Physical u (f x) (t.map f) := by
  have lo (y) (hy : w.Site y) := e.less hy.mem s.mem l
  cases t with
  | imp | all => exact ⟨h.1.map e s l,e.prior s l h.2⟩
  | unit | empty => trivial
  | member => exact Real.live_map e h l.le lo
  | query i k a =>
    have before : Present w c k := fun j => ⟨(h.1 j).1,(h.1 j).2.trans l⟩
    refine ⟨h.1.map e s l,(e.ordered before).mpr h.2.1,
      fun j => Real.live_map e (h.2.2.1 j) l.le lo,?_⟩
    intro j
    obtain ⟨p,q⟩ := h.2.2.2 j
    exact ⟨e.ord _ p (q.trans l),lo _ (World.ordinal p) q⟩

def relabel (f : X → X) (q : Prices.Price K X) : Prices.Price K X :=
  toLex ((ofLex q).1,move f (ofLex q).2)

theorem fixed_map (e : World.Embed T.W w c u f) (j d : ℕ)
    (s : T.inWorld w (T.fixed j d)) :
    T.fixed j d = relabel f (T.fixed j d) := by
  have eq : f (T.anchor d) = T.anchor d := by
    have l : T.anchor d < T.A.sep := T.A.below _
    exact e.anchors _ (World.mem_low.mpr ⟨s 0 _ rfl,l.trans e.cut.high⟩) l.le
  unfold relabel fixed
  simp only [ofLex_toLex]
  congr 2
  funext i
  change (↑(T.anchor d) : WithTop X) = ↑(f (T.anchor d))
  rw [eq]

theorem dyn_map (e : World.Embed T.W w c u f) (i d : ℕ)
    {k : Aux.Keys K X} (a : Present w c k) :
    T.dyn u i (f ∘ k) d = relabel f (T.dyn w i k d) := by
  unfold relabel dyn
  simp only [ofLex_toLex]
  congr 2
  funext j
  simp only [move,Pi.toLex_apply,comp_apply,e.slots _ (a j).1 (a j).2,WithTop.map_coe]

theorem Physical.price (h : T.Physical w x t) (e : World.Embed T.W w c u f)
    (l : x < c) (s : T.inWorld w (T.charge w d t)) :
    T.charge u d (t.map f) = relabel f (T.charge w d t) := by
  have prior (k : Aux.Keys K X) (p : Present w x k) : Present w c k :=
    fun i => ⟨(p i).1,(p i).2.trans l⟩
  cases t with
  | unit | empty | member => exact fixed_map e _ _ s
  | query i t a => exact dyn_map e _ _ (prior _ h.1)
  | imp M | all M =>
    cases M with
    | outer => exact fixed_map e _ _ s
    | localAt => exact dyn_map e _ _ (prior _ h.1.1)

variable [WellFoundedLT X]

theorem Holds.cast (h : T.Holds w d t) (s : Same t l) : T.Holds w d l := by
  obtain ⟨x,a,b,c,e,z,m,g⟩ := h
  rw [s.charge T w d] at c e
  exact ⟨x,a,s.physical b,c,e,z,m.trans s,g⟩

theorem Holds.map (h : T.Holds w d t) (e : World.Embed T.W w w.b u f)
    (z : ∀ x, w.Site x → T.Edge (T.charge w d t) x w.b →
      T.inWorld w (T.charge w d t) → T.Edge (relabel f (T.charge w d t)) (f x) u.b) :
    T.Holds u d (t.map f) := by
  obtain ⟨x,a,b,c,h,l,m,g⟩ := h
  have lt := h.lt
  refine ⟨f x,e.sites _ a lt,b.map e a lt,?_,?_,l.map f,m.map f,g.transport a lt e⟩
  · rw [b.price e lt c]
    exact World.support_map c (fun y hy => e.points _ (by rwa [World.below_iff]))
  · rw [b.price e lt c]
    exact z _ a h c

structure Flow (T : Setup K r m D X) (w u : T.State) (f : X → X) (p : Prices.Price K X) :
    Prop extends World.Embed T.W w w.b u f where
  ends : ∀ q, q < p → ∀ x, w.Site x → T.Edge q x w.b → T.inWorld w q →
    T.Edge (relabel f q) (f x) u.b

variable {q : Prices.Price K X}

theorem Flow.transport (e : T.Flow w u f q) (h : T.Holds w d t)
    (l : T.charge w d t < q) : T.Holds u d (t.map f) :=
  h.map e.toEmbed (e.ends _ l)

theorem Flow.all (e : T.Flow w u f q) (h : T.Holds w d t)
    (l : r+2 ≤ (ofLex q).1) : T.Holds u d (t.map f) :=
  e.transport h (Prod.Lex.lt_iff.mpr (.inl ((T.band _ _ _).trans_le l)))

theorem Flow.push (e : T.Flow w u f q) (l : r+2 ≤ (ofLex q).1) :
    T.data.Push w u (ren K r m f) := by
  refine ⟨fun h => e.ready h,?_⟩
  intro v d p a h
  change T.Holds u d (label (Mode.map f .outer) (Store.map f v) p)
  rw [e.toEmbed.label (M := .outer) trivial a p]
  exact e.all h l

omit [WellFoundedLT X] in
theorem copy_flow (q : Prices.Price K X)
    (e : World.Copy T.W w u f c (ofLex q).1 (ofLex q).2) : T.Flow w u f q :=
  ⟨e.toEmbed,fun _ l _ hx h s => e.returns _ _ _ hx.mem s (Prices.earlier.mp l) h⟩

end Setup
end OmegaY.PTO.Gap.Comp
