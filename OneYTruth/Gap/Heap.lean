import OneYTruth.Gap.Unpack

/-!
# Stored environments and two simultaneous copies (§§3.1, 4.3, 5.2)

Store skeletons separately from the injection that places them. A cell keeps
its closed instructions and numeric parameters, hidden names, whole blocks,
and all captured edges (including reserves). Shape and operational typing of
instructions are separate obligations. Here we show that addresses really
can be shared, and that no external answers appear during relocation.
-/

namespace OmegaY.PTO.Gap.Heap
open OmegaY.Keys
universe u
variable {K L r n i j : ℕ} {X : Type u} [LinearOrder X]
  {W : Bands K r X} {f g h : Fin n → X} {b : X} {c d : Fin n}
  {q : Key K X}

inductive Op where
  | closure (pc : ℕ)
  | unit
  | register (body : ℕ)
  | member (value : ℕ)
  | external (value : ℕ)
  | slot (index : ℕ)
  | reserve

structure Link (K : ℕ) (A : Type u) where
  src : A
  band : ℕ
  key : Fin K → Option A

structure Cell (K L : ℕ) (A : Type u) where
  op : Op
  args : List ℕ
  ty : NameTy K A (OBlock L A)
  names : List A
  blocks : List (OBlock L A)
  env : List (Link K A)

abbrev Store (K L n : ℕ) := Fin n → Cell K L (Fin n)

def Link.map (l : Link K (Fin n)) (f : Fin n → X) : Link K X :=
  ⟨f l.src, l.band, fun i => (l.key i).map f⟩

def Cell.place (a : Cell K L (Fin n)) (f : Fin n → X) : Cell K L X :=
  ⟨a.op, a.args, a.ty.atNames f, a.names.map f, a.blocks.map (fun t => f ∘ t),
    a.env.map (fun l => l.map f)⟩

structure Valid (W : Bands K r X) (H : Store K L n) (f : Fin n → X) : Prop where
  mono : StrictMono f
  prior : ∀ m, (H m).ty.Prior m
  names : ∀ m z, z ∈ (H m).names → z < m
  blocks : ∀ m a, a ∈ (H m).blocks → ∀ z, a z < m
  links : ∀ m l, l ∈ (H m).env → W.R l.band (eval l.key f) (f l.src) (f m)

variable {H : Store K L n}

theorem Valid.move (s : Valid W H f) (a : Reflected W f g c i q b) :
    Valid W H g :=
  ⟨a.mono, s.prior, s.names, s.blocks, fun m l w => a.inner _ _ _ _ (s.links m l w)⟩

/-- In particular the invoked closure itself keeps its stored addresses. -/
theorem Valid.freeze (s : Valid W H f) (m : Fin n)
    (fix : ∀ z, z < m → g z = f z) : (H m).place g = (H m).place f := by
  have T : (H m).ty.atNames g = (H m).ty.atNames f := by
    apply (H m).ty.rename_congr_on (s.prior m) fix
    intro a ha
    exact funext fun z => fix _ (ha z)
  have N : (H m).names.map g = (H m).names.map f :=
    List.map_congr_left (fun z w => fix z (s.names m z w))
  have B : (H m).blocks.map (fun t => g ∘ t) = (H m).blocks.map (fun t => f ∘ t) := by
    apply List.map_congr_left
    exact fun a w => funext fun z => fix _ (s.blocks m a w z)
  have E : (H m).env.map (fun l => l.map g) = (H m).env.map (fun l => l.map f) := by
    apply List.map_congr_left
    intro l w
    have e := s.links m l w
    have a := fix l.src (s.mono.lt_iff_lt.mp (W.valid e).2.2)
    have k : (fun i => (l.key i).map g) = (fun i => (l.key i).map f) := by
      funext z
      cases he : l.key z with
      | none => rfl
      | some u => simp [fix u (Unpack.support_lt s.mono e z u he)]
    unfold Link.map
    rw [a,k]
  unfold Cell.place
  rw [T,N,B,E]

/-- A lookup relation which has no cells outside the two images. -/
def Read (H : Store K L n) (f g : Fin n → X) (x : X) (a : Cell K L X) : Prop :=
  (∃ m, f m = x ∧ (H m).place f = a) ∨ (∃ m, g m = x ∧ (H m).place g = a)

theorem single (s : Valid W H f) (sg : StrictMono g)
    (fix : ∀ z, z < c → g z = f z) (low : ∀ z, g z < f c)
    {x : X} {a a' : Cell K L X} (ha : Read H f g x a) (ha' : Read H f g x a') :
    a = a' := by
  have cross (m l : Fin n) (e : g m = f l) : (H m).place g = (H l).place f := by
    obtain ⟨rfl,u⟩ := (OBlock.overlap_iff s.mono sg fix low m l).mp e
    exact s.freeze m (fun z p => fix z (p.trans u))
  rcases ha with ⟨m,rfl,rfl⟩ | ⟨m,rfl,rfl⟩ <;>
    rcases ha' with ⟨l,e,rfl⟩ | ⟨l,e,rfl⟩
  · rw [s.mono.injective e]
  · exact (cross _ _ e).symm
  · exact cross _ _ e.symm
  · rw [sg.injective e]

omit [LinearOrder X] in
theorem answers (H : Store K L n) (f g : Fin n → X) (z : ℕ) :
    (∃ x a, Read H f g x a ∧ a.op = .external z) ↔ ∃ m, (H m).op = .external z := by
  constructor
  · rintro ⟨x,a,(⟨m,rfl,rfl⟩ | ⟨m,rfl,rfl⟩),e⟩ <;> exact ⟨m,e⟩
  · rintro ⟨m,e⟩
    exact ⟨f m, (H m).place f, Or.inl ⟨m,rfl,rfl⟩, e⟩

def Link.price (l : Link K X) : Key K X :=
  toLex fun i => match l.key i with
    | none => ⊤
    | some z => ↑z

omit [LinearOrder X] in
theorem Link.realize (l : Link K (Fin n)) (f : Fin n → X) :
    (l.map f).price = eval l.key f := by
  funext i
  simp only [price, Link.map, eval, Pi.toLex_apply]
  cases l.key i <;> rfl

/-- Every reference, even a key position in a private capture, lands at
an occupied address strictly below the referencing cell. -/
def Closed (W : Bands K r X) (R : X → Cell K L X → Prop) : Prop :=
  ∀ x a, R x a →
    let prior := fun y => y < x ∧ ∃ v, R y v
    (∀ z ∈ a.names, prior z) ∧ (∀ t ∈ a.blocks, ∀ z, prior (t z)) ∧
    ∀ l ∈ a.env, prior l.src ∧ W.R l.band l.price l.src x ∧
      (∀ i z, l.key i = some z → prior z)

theorem closed (s : Valid W H f) (t : Valid W H g) :
    Closed W (Read H f g) := by
  intro x a lookup
  have one (h : Fin n → X) (ok : Valid W H h)
      (get : ∀ m, Read H f g (h m) ((H m).place h))
      (m : Fin n) (atx : h m = x) (isa : (H m).place h = a) :
      let prior := fun y => y < x ∧ ∃ v, Read H f g y v
      (∀ z ∈ a.names, prior z) ∧ (∀ w ∈ a.blocks, ∀ z, prior (w z)) ∧
      ∀ l ∈ a.env, prior l.src ∧ W.R l.band l.price l.src x ∧
        (∀ i z, l.key i = some z → prior z) := by
    rw [← atx,← isa]
    have pr (z) (p : z < m) : h z < h m ∧ ∃ v, Read H f g (h z) v :=
      ⟨ok.mono p,_,get z⟩
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact pr _ (ok.names _ j hj)
    · intro w hw z
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      exact pr _ (ok.blocks _ j hj z)
    · intro l hl
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
      have e := ok.links m u hu
      refine ⟨pr _ (ok.mono.lt_iff_lt.mp (W.valid e).2.2),?_,?_⟩
      · rw [Link.realize]
        exact e
      · intro i z eq
        change (u.key i).map h = some z at eq
        obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp eq
        exact pr _ (Unpack.support_lt ok.mono e i j hj)
  rcases lookup with ⟨m,p,q⟩ | ⟨m,p,q⟩
  · exact one f s (fun z => Or.inl ⟨z,rfl,rfl⟩) m p q
  · exact one g t (fun z => Or.inr ⟨z,rfl,rfl⟩) m p q

/-- Consequences of any overlay with the prescribed overlap. -/
structure Overlay (W : Bands K r X) (H : Store K L n) (f g : Fin n → X) (c : Fin n) :
    Prop where
  first : Valid W H f
  second : Valid W H g
  fix : ∀ z, z < c → g z = f z
  below : ∀ z, g z < f c

theorem Overlay.unique (a : Overlay W H f g c) {x : X} {v w : Cell K L X}
    (v' : Read H f g x v) (w' : Read H f g x w) : v = w :=
  single a.first a.second.mono a.fix a.below v' w'

theorem Overlay.closed (a : Overlay W H f g c) : Closed W (Read H f g) :=
  Heap.closed a.first a.second

/-- Applying this to the two copies used by comprehension shares all stored
environments in the common prefix, not just their public type fields. -/
theorem overlay_twins (s : Valid W H f) {u : Template K n}
    (a : Unpack.Twins W f g h c i u b) : Overlay W H h g c :=
  ⟨s.move a.second, s.move a.first, a.fix, a.sep⟩

/-- A guard cut of a real store followed by the return of evidence. The
invoked closure at f d stays at the old endpoint. Its body, hidden captures
and reserve still refer to the same prefix, which can coexist with the
copied witness. The contents of the witness slots need not precede c. -/
theorem callback (s : Valid W H f) (strong : Strong W) (bd : ∀ z, f z < b)
    {k : ℕ} {u : Key K X}
    (invoke : W.R k u (f d) b) (guard : W.R i q (f c) (f d))
    (P : PublicTy K L n) (frozen : P.Frozen c) (a : OBlock L (Fin n))
    (ad : ∀ z, a z < d) (x : Fin n) (typed : (H x).ty = P.openWitness a)
    (v : Template K n) (first : Earlier j (eval v f) k u) (low : Earlier j (eval v f) i q)
    (edge : W.R j (eval v f) (f x) b) :
    ∃ g h, Overlay W H g h c ∧ (∀ z, g z < f d) ∧ (∀ z, z < d → g z = f z) ∧
      (H d).place g = (H d).place f ∧
      (∀ z, z < d → Read H g h (f z) ((H z).place f)) ∧
      (∀ z, h (a z) < f c) ∧ ((H x).place h).ty = P.interpret f (h ∘ a) ∧
      Earlier j (eval v h) i q ∧ W.R j (eval v h) (h x) (f d) ∧ f d < b := by
  obtain ⟨g,h,E,A,B,_,bound,_,_,_,price,back,dec⟩ :=
    two_cuts strong s.mono bd invoke guard (fun z => (H z).ty) s.prior P frozen a ad x
      typed v first low edge
  have cd := s.mono.lt_iff_lt.mp (W.valid guard).2.2
  refine ⟨g,h,⟨s.move A,(s.move A).move B,B.fix,B.below⟩,A.below,A.fix,
    s.freeze d A.fix,?_,bound,?_,price,back,dec⟩
  · exact fun z zd => Or.inl ⟨z,A.fix z zd,s.freeze z (fun w wz => A.fix w (wz.trans zd))⟩
  · change (H x).ty.atNames h = _
    rw [typed]
    exact P.public_rebind a f h c (fun m l => (B.fix m l).trans (A.fix m (l.trans cd))) frozen

end OmegaY.PTO.Gap.Heap
#print axioms OmegaY.PTO.Gap.Heap.callback
#print axioms OmegaY.PTO.Gap.Heap.closed
#print axioms OmegaY.PTO.Gap.Heap.single
#print axioms OmegaY.PTO.Gap.Heap.answers
