import OneYTruth.Gap.CompReflect

/-! A registered name carries its defining instance, not a proof of
membership. This is the hereditarily unfolded record representation.
Applying an embedding to this representation moves every captured name. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function
variable {k r K m L : ℕ} {X : Type} {f g : X → X}

inductive Real (K r m : ℕ) (X : Type) where
  | outside
  | registered (loc : X) (predicate : F K r m) (var : ℕ)
      (num : ℕ → ℕ) (real : ℕ → Real K r m X) (ord : ℕ → X)

abbrev Store (K r m : ℕ) (X : Type) := Vals (Real K r m X) X

def Real.rename (f : X → X) : Real K r m X → Real K r m X
  | .outside => .outside
  | .registered l p i n a o => .registered (f l) p i n (fun j => (a j).rename f) (f ∘ o)

def ren (K r m : ℕ) (f : X → X) : Ren (Real K r m X) X := ⟨Real.rename f,f⟩

def Store.map (f : X → X) (v : Store K r m X) := (ren K r m f).act v

theorem Real.comp (f g : X → X) (y : Real K r m X) :
    (y.rename f).rename g = y.rename (g ∘ f) := by
  induction y with
  | outside => rfl
  | registered l p i n a o ih =>
    simp only [rename,ih]
    rfl

@[simp] theorem Real.ident (y : Real K r m X) : y.rename id = y := by
  induction y with
  | outside => rfl
  | registered l p i n a o ih => simp only [rename,ih,id_eq,id_comp]

theorem Store.compose (f g : X → X) (v : Store K r m X) :
    map g (map f v) = map (g ∘ f) v := by
  dsimp only [Store.map,Ren.act,ren]
  congr 1
  funext x
  exact Real.comp _ _ _

@[simp] theorem Store.ident (v : Store K r m X) : map id v = v := by
  dsimp only [Store.map,Ren.act,ren]
  rw [id_comp]
  congr 1
  funext x
  exact Real.ident _

def next (f : X → X) : (s : Kind) → Arg (Real K r m X) X s → Arg (Real K r m X) X s
  | .num => id
  | .set => Real.rename f
  | .ord => f

theorem Store.write (f : X → X) (v : Store K r m X) (s : Kind) (i : ℕ)
    (a : Arg (Real K r m X) X s) :
    map f (put v s i a) = put (map f v) s i (next f s a) := by
  cases s <;> simp only [map,put,next,Ren.act,ren,id_eq,comp_update] at *

variable [LinearOrder X] {sep : X} {arity : ℕ} {W : Bands arity k X}
  {w u : World L X sep} {a b c x y : X} {v : Store K r m X}

def Real.live (w : World L X sep) (b : X) : Real K r m X → Prop
  | .outside => True
  | .registered x _ _ _ reg ord =>
    w.Site x ∧ x < b ∧ (∀ i, live w x (reg i)) ∧ ∀ i, ord i ∈ w.ord ∧ ord i < x

def Live (w : World L X sep) (b : X) :
    (s : Kind) → Arg (Real K r m X) X s → Prop
  | .num, _ => True
  | .set, y => y.live w b
  | .ord, a => a ∈ w.ord ∧ (a : X) < b

def Ready (w : World L X sep) (b : X) (v : Store K r m X) :=
    ∀ s i, Live w b s (get v s i)

def Prior (w : World L X sep) (b : X) (v : Store K r m X) (p : F K r m) :=
    ∀ s i, p.free s i → Live w b s (get v s i)

theorem Ready.prior (ok : Ready w b v) (p) : Prior w b v p := fun s i _ => ok s i

theorem Ready.sub (ok : Ready w b v) (σ : Names) : Ready w b (v.subst σ) := by
  intro s i
  cases s with
  | num => trivial
  | set => exact ok .set (σ.real i)
  | ord => exact ok .ord (σ.ord i)

theorem Ready.write {s} {z : Arg (Real K r m X) X s} (ok : Ready w b v)
    (hl : Live w b s z) (i) : Ready w b (put v s i z) := by
  intro t j
  by_cases h : s = t ∧ j = i
  · obtain ⟨rfl,rfl⟩ := h
    rw [get_put]
    exact hl
  cases s <;> cases t <;> simp only [put,get,true_and] at * <;>
    first | exact ok .num j | exact ok .ord j | exact ok .set j |
      rw [update_of_ne h]; first | exact ok .num j | exact ok .ord j | exact ok .set j

theorem World.Embed.less (e : World.Embed W w c u f) {x b : X}
    (px : x ∈ w.points) (pb : b ∈ w.points) (bc : b < c) (xb : x < b) :
    f x < f b := e.mono (World.mem_low.mpr ⟨px,xb.trans bc⟩)
      (World.mem_low.mpr ⟨pb,bc⟩) xb

theorem Real.live_map {Y : Real K r m X} (e : World.Embed W w c u f)
    (h : Y.live w b) (bc : b ≤ c)
    (lo : ∀ x, w.Site x → x < b → f x < a) : (Y.rename f).live u a := by
  induction Y generalizing a b with
  | outside => trivial
  | registered x p i n reg ord ih =>
    obtain ⟨site,lt,stored,before⟩ := h
    have hi := lt.trans_le bc
    refine ⟨e.sites _ site hi,lo _ site lt,?_,?_⟩
    · exact fun j => ih j (stored j) hi.le (fun z dz => e.less dz.mem site.mem hi)
    · intro j
      obtain ⟨hz,l⟩ := before j
      exact ⟨e.ord _ hz (l.trans hi),e.less (World.ordinal hz).mem site.mem hi l⟩

theorem World.Embed.live (e : World.Embed W w c u f) (bc : b ≤ c)
    (lo : ∀ x, w.Site x → x < b → f x < a)
    {s} {z : Arg (Real K r m X) X s} (h : Live w b s z) :
    Live u a s (next f s z) := by
  cases s with
  | num => trivial
  | set => exact Real.live_map e h bc lo
  | ord => exact ⟨e.ord z h.1 (h.2.trans_le bc),lo _ (World.ordinal h.1) h.2⟩

theorem World.Embed.ready (e : World.Embed W w c u f)
    (ok : Ready w c v) : Ready u u.b (Store.map f v) := by
  intro s i
  have a := e.live le_rfl (fun x hx l => u.below _ (e.sites _ hx l).mem) (ok s i)
  cases s <;> exact a

theorem World.Embed.prior {p : F K r m} (e : World.Embed W w c u f)
    (atx : w.Site x) (xc : x < c) (h : Prior w x v p) :
    Prior u (f x) (Store.map f v) p := by
  intro s i hi
  have a := e.live xc.le (fun z hz => e.less hz.mem atx.mem xc) (h s i hi)
  cases s <;> exact a

theorem Real.fixed {Y : Real K r m X} (live : Y.live w c)
    (fix : ∀ x, w.Site x → x < c → f x = x) : Y.rename f = Y := by
  induction Y generalizing c with
  | outside => rfl
  | registered l p i n reg ord ih =>
    obtain ⟨h,lt,a,b⟩ := live
    have reals : (fun j => (reg j).rename f) = reg :=
      funext (fun j => ih j (a j) (fun z hz l' => fix z hz (l'.trans lt)))
    have ords : f ∘ ord = ord := funext fun j =>
      fix _ (World.ordinal (b j).1) ((b j).2.trans lt)
    rw [rename,fix _ h lt,reals,ords]

end OmegaY.PTO.Gap.Comp
