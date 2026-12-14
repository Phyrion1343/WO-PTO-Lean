import OneYTruth.Gap.Merge
import OneYTruth.Gap.Allocation

/-!
# Extending a serialized heap with new records

An instruction can mention any earlier address in its type, names and
ordinal blocks. Its captured links must be available at the new location.
The two-cell construction below uses a fresh reserve as the first link
of the newly stored closure or ticket.
-/
namespace OmegaY.PTO.Gap.Heap.Append
open OmegaY.Keys
universe u
variable {K L r n i j : ℕ} {X : Type u} [LinearOrder X]
  {W : Bands K r X} {f g : Fin n → X} {b e x : X} {c : Fin n}
  {H : Store K L n} {a : Cell K L (Fin n)} {q : Key K X}

def push (H : Store K L n) (a : Cell K L (Fin n)) : Store K L (n+1) :=
  Fin.snoc (α := fun _ => Cell K L (Fin (n+1))) (fun z => (H z).place Fin.castSucc)
    (a.place Fin.castSucc)

def extend (f : Fin n → X) (e : X) : Fin (n+1) → X :=
  Fin.snoc (α := fun _ => X) f e

@[simp] theorem old (H : Store K L n) (a : Cell K L (Fin n)) (z : Fin n) :
    push H a z.castSucc = (H z).place Fin.castSucc := Fin.snoc_castSucc _ _ z

@[simp] theorem last (H : Store K L n) (a : Cell K L (Fin n)) :
    push H a (Fin.last n) = a.place Fin.castSucc := Fin.snoc_last _ _

omit [LinearOrder X] in
@[simp] theorem old_addr (f : Fin n → X) (e : X) (z : Fin n) :
    extend f e z.castSucc = f z := Fin.snoc_castSucc _ _ z

omit [LinearOrder X] in
@[simp] theorem last_addr (f : Fin n → X) (e : X) :
    extend f e (Fin.last n) = e := Fin.snoc_last _ _

omit [LinearOrder X] in
theorem prefix_real (H : Store K L n) (a : Cell K L (Fin n)) (f : Fin n → X) (e : X)
    (z : Fin n) : (push H a z.castSucc).place (extend f e) = (H z).place f := by
  rw [old,Cell.reindex,show extend f e ∘ Fin.castSucc = f from Fin.snoc_comp_castSucc]

omit [LinearOrder X] in
theorem last_real (H : Store K L n) (a : Cell K L (Fin n)) (f : Fin n → X) (e : X) :
    (push H a (Fin.last n)).place (extend f e) = a.place f := by
  rw [last,Cell.reindex,show extend f e ∘ Fin.castSucc = f from Fin.snoc_comp_castSucc]

theorem answers (H : Store K L n) (a : Cell K L (Fin n)) (w : ℕ) :
    (∃ z, (push H a z).op = .external w) ↔
      (∃ z, (H z).op = .external w) ∨ a.op = .external w := by
  constructor
  · rintro ⟨z,h⟩
    cases z using Fin.lastCases with
    | last => rw [last] at h; exact .inr h
    | cast z => rw [old] at h; exact .inl ⟨z,h⟩
  · rintro (⟨z,h⟩|h)
    · refine ⟨z.castSucc,?_⟩
      rw [old]; exact h
    · refine ⟨Fin.last n,?_⟩
      rw [last]; exact h

theorem mono (s : StrictMono f) (bd : ∀ z, f z < e) : StrictMono (extend f e) := by
  intro y z
  cases y using Fin.lastCases <;> cases z using Fin.lastCases
  · exact fun h => (lt_irrefl _ h).elim
  · exact fun h => (not_lt_of_ge (Fin.le_last _) h).elim
  · intro _
    rw [old_addr,last_addr]
    exact bd _
  · intro h
    rw [old_addr,old_addr]
    exact s (Fin.strictMono_castSucc.lt_iff_lt.mp h)

theorem prior_last (T : NameTy K (Fin n) (OBlock L (Fin n))) :
    (T.atNames Fin.castSucc).Prior (Fin.last n) := by
  have one (z : NRef (Fin n)) :
      (z.map Fin.castSucc).Supports (· < Fin.last n) := by
    cases z with
    | bound => trivial
    | free x => exact Fin.castSucc_lt_last x
  have all (z : NRef (OBlock L (Fin n))) :
      (z.map (fun t => Fin.castSucc ∘ t)).Supports (fun t => ∀ y, t y < Fin.last n) := by
    cases z with
    | bound => trivial
    | free x => exact fun y => Fin.castSucc_lt_last (x y)
  unfold NameTy.Prior NameTy.atNames
  induction T <;> simp only [NameTy.Supports,NameTy.rename] at *
  case predicate =>
    refine ⟨fun _ => all _,?_,?_⟩
    · intro z h
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      exact one y
    · intro z h
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      exact all y
  case atStage _ _ ih => exact ⟨fun _ => all _,ih⟩
  case imp _ _ ih ik => exact ⟨ih,ik⟩
  all_goals first | trivial | exact one _ | exact ⟨all _,all _⟩

def Available (W : Bands K r X) (a : Cell K L (Fin n)) (f : Fin n → X) (e : X) : Prop :=
  ∀ l ∈ a.env, W.R l.band (eval l.key f) (f l.src) e

theorem valid (s : Valid W H f) (bd : ∀ z, f z < e) (links : Available W a f e) :
    Valid W (push H a) (extend f e) := by
  have all (z : Fin (n+1)) : Local W (extend f e) z (push H a z) := by
    cases z using Fin.lastCases with
    | cast z =>
      rw [old]
      exact s.lift_cell Fin.castSucc Fin.strictMono_castSucc _ (old_addr f e) z
    | last =>
      rw [last]
      refine ⟨prior_last _,?_,?_,?_⟩
      · intro y h
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
        exact Fin.castSucc_lt_last t
      · intro t h y
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
        exact Fin.castSucc_lt_last (v y)
      · intro l h
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        change W.R v.band (eval (relabel v.key Fin.castSucc) (extend f e))
          (extend f e v.src.castSucc) (extend f e (Fin.last n))
        rw [old_addr,last_addr,eval_relabel_of_labels _ _ _ _ (old_addr f e)]
        exact links v hv
  exact ⟨mono s.mono bd,fun z => (all z).prior,fun z => (all z).names,
    fun z => (all z).blocks,fun z => (all z).links⟩


def reserve : Cell K L (Fin n) := ⟨.reserve,[],.bot,[],[],[]⟩

def capture (a : Cell K L (Fin n)) (j : ℕ) (t : Template K n) : Cell K L (Fin (n+1)) :=
  let v := a.place Fin.castSucc
  { v with env := ⟨Fin.last n,j,relabel t Fin.castSucc⟩ :: v.env }

def install (H : Store K L n) (a : Cell K L (Fin n)) (j : ℕ) (t : Template K n) :
    Store K L (n+2) :=
  push (push H reserve) (capture a j t)

def addresses (g : Fin n → X) (e y : X) : Fin (n+2) → X := extend (extend g e) y

variable {t : Template K n} {y : X}

theorem valid_reserve (s : Valid W H g) (bd : ∀ z, g z < e) :
    Valid W (push H reserve) (extend g e) :=
  valid s bd (by simp [Available,reserve])

theorem valid_capture (s : Valid W H g) (bd : ∀ z, g z < e)
    (pay : W.R j (eval t g) e y) (links : Available W a g y) :
    Valid W (install H a j t) (addresses g e y) := by
  apply valid (valid_reserve s bd)
  · have ey := (W.valid pay).2.2
    intro z
    cases z using Fin.lastCases with
    | last => rw [last_addr]; exact ey
    | cast z => rw [old_addr]; exact (bd z).trans ey
  · intro l h
    rcases List.mem_cons.mp h with rfl | h
    · change W.R j (eval (relabel t Fin.castSucc) (extend g e)) (extend g e (Fin.last n)) y
      rw [last_addr,eval_relabel_of_labels _ _ _ _ (old_addr g e)]
      exact pay
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      change W.R v.band (eval (relabel v.key Fin.castSucc) (extend g e))
        (extend g e v.src.castSucc) y
      rw [old_addr,eval_relabel_of_labels _ _ _ _ (old_addr g e)]
      exact links v hv

theorem install_answers (H : Store K L n) (a : Cell K L (Fin n)) (j : ℕ)
    (t : Template K n) (w : ℕ) :
    (∃ z, (install H a j t z).op = .external w) ↔
      (∃ z, (H z).op = .external w) ∨ a.op = .external w := by
  rw [install,answers,answers]
  simp only [reserve,reduceCtorEq,or_false]
  rfl

omit [LinearOrder X] in
theorem install_prefix (H : Store K L n) (a : Cell K L (Fin n)) (j : ℕ)
    (t : Template K n) (g : Fin n → X) (e y : X) (z : Fin n) :
    addresses g e y z.castSucc.castSucc = g z ∧
    (install H a j t z.castSucc.castSucc).place (addresses g e y) = (H z).place g := by
  simp only [addresses,install,old_addr,prefix_real,and_self]

omit [LinearOrder X] in
theorem install_reserve (H : Store K L n) (a : Cell K L (Fin n)) (j : ℕ)
    (t : Template K n) (g : Fin n → X) (e y : X) :
    addresses g e y (Fin.last n).castSucc = e ∧
    (install H a j t (Fin.last n).castSucc).place (addresses g e y) =
      reserve.place g := by
  simp only [addresses,install,old_addr,last_addr,prefix_real,last_real,and_self]

omit [LinearOrder X] in
/-- The environment contains the new reserve in addition to exactly
the old captured links, and the rest of the cell is unchanged. -/
theorem install_last (H : Store K L n) (a : Cell K L (Fin n)) (j : ℕ)
    (t : Template K n) (g : Fin n → X) (e y : X) :
    addresses g e y (Fin.last (n+1)) = y ∧
    (install H a j t (Fin.last (n+1))).place (addresses g e y) =
      { a.place g with env := ⟨e,j,fun i => (t i).map g⟩ :: (a.place g).env } := by
  refine ⟨last_addr _ _,?_⟩
  rw [install,addresses,last_real]
  let link : Link K (Fin (n+1)) := ⟨Fin.last n,j,relabel t Fin.castSucc⟩
  have move : link.map (extend g e) = ⟨e,j,fun i => (t i).map g⟩ := by
    simp only [link,Link.map,last_addr,relabel,Option.map_map,
      show extend g e ∘ Fin.castSucc = g from Fin.snoc_comp_castSucc]
  let v := (a.place Fin.castSucc).place (extend g e)
  change { v with env := link.map (extend g e) :: v.env } = _
  have veq : v = a.place g := by
    unfold v
    rw [Cell.reindex,show extend g e ∘ Fin.castSucc = g from Fin.snoc_comp_castSucc]
  rw [move,veq]

variable {m : ℕ} {v : Fin m → X}

theorem spawned (s : Valid W H g) (p : Allocation.Spawned W g x j (eval t g) e v)
    (links : Available W a g x) (u : Fin m) :
    Valid W (install H a j t) (addresses g e (v u)) ∧
    (∀ z, addresses g e (v u) z < x) ∧
    Available W a g e ∧ Available W a g (v u) := by
  have reaches (l) (hl : l ∈ a.env) := p.available _ _ _ (links l hl)
  have body : Available W a g (v u) := fun l h => (reaches l h).2 u
  have ok := valid_capture s p.prior (p.bodies u) body
  refine ⟨ok,?_,fun l h => (reaches l h).1,body⟩
  intro z
  apply lt_of_le_of_lt (ok.mono.monotone (Fin.le_last z))
  rw [addresses,last_addr]
  exact (W.valid (p.result u)).2.2

/-- A dynamic template may depend on the post-reflection diagram.
A closure or ticket is appended with one new reserve, and every old
capture needed by its payload is checked at the pre-reflection bound. -/
theorem allocate (strong : Strong W) (s : Valid W H f) (control : W.R i q (f c) b)
    (copy : Reflected W f g c i q b) (cheap : Earlier j (eval t g) i q)
    (legal : Monotone (fun k => eval t g k))
    (low : ∀ l ∈ a.env, Earlier l.band (eval l.key f) i q)
    (links : Available W a f b) :
    ∃ (e y : X), Valid W (install H a j t) (addresses g e y) ∧
      (∀ z, addresses g e y z < f c) ∧
      W.R j (eval t g) e y ∧ W.R j (eval t g) y (f c) ∧
      Available W a g e ∧ Available W a g y ∧ Available W a g (f c) := by
  obtain ⟨e,v,p⟩ := Allocation.allocate_template strong control copy t cheap legal 1
  have next : Available W a g (f c) :=
    fun l h => copy.returned _ _ _ (low l h) (links l h)
  obtain ⟨ok,bd,he,hy⟩ := spawned (s.move copy) p next 0
  exact ⟨e,v 0,ok,bd,p.bodies 0,p.result 0,he,hy,next⟩


variable {N : ℕ} {T : Store K L N} {p : Fin N → X}

omit [LinearOrder X] in
/-- New cells are the only additions. Every older stored instruction
is read at its previous address with the same interpreted value. -/
theorem push_read (H : Store K L n) (a : Cell K L (Fin n)) (f : Fin n → X)
    (e z : X) (w : Cell K L X) :
    (∃ d, extend f e d = z ∧ (push H a d).place (extend f e) = w) ↔
      (∃ d, f d = z ∧ (H d).place f = w) ∨ (e = z ∧ a.place f = w) := by
  constructor
  · rintro ⟨d,hd⟩
    cases d using Fin.lastCases with
    | last => rw [last_addr,last_real] at hd; exact .inr hd
    | cast d => rw [old_addr,prefix_real] at hd; exact .inl ⟨d,hd⟩
  · rintro (⟨d,hd⟩|hd)
    · refine ⟨d.castSucc,?_⟩
      rw [old_addr,prefix_real]; exact hd
    · refine ⟨Fin.last n,?_⟩
      rw [last_addr,last_real]; exact hd

theorem change_index (s : Allocation.Spawned W f x j q e v)
    (ι : Fin N → Fin n) (ids : ∀ z, f (ι z) = p z) :
    Allocation.Spawned W p x j q e v := by
  refine ⟨fun z => ids z ▸ s.prior (ι z),s.keys,s.reserve,s.mono,
    s.bodies,s.siblings,s.result,?_,s.expose⟩
  intro l t a
  have h := s.available l (relabel t ι) (ι a)
  rw [ids,eval_relabel_of_labels _ _ _ _ ids] at h
  exact h

theorem relabel_available (s : Available W a f x)
    (ι : Fin n → Fin N) (ids : ∀ z, p (ι z) = f z) :
    Available W (a.place ι) p x := by
  intro l h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  change W.R w.band (eval (relabel w.key ι) p) (p (ι w.src)) x
  rw [ids,eval_relabel_of_labels _ _ _ _ ids]
  exact s w hw

/-- Both components may contribute addresses to the price and the
payload, including private captured keys. An overlap needs no new slots. -/
theorem merged (h : Merge W H f g T p)
    {τ : Template K (n+n)} {A : Cell K L (Fin (n+n))}
    (s : Allocation.Spawned W (Fin.append f g) x j (eval τ (Fin.append f g)) e v)
    (links : Available W A (Fin.append f g) x) (u : Fin m) :
    ∃ ι : Fin (n+n) → Fin N,
      (∀ z, p (ι z) = Fin.append f g z) ∧
      let F := addresses p e (v u)
      let S := install T (A.place ι) j (relabel τ ι)
      Valid W S F ∧ (∀ z, F z < x) ∧
      (∀ w, (∃ z, (S z).op = .external w) ↔
        (∃ z, (H z).op = .external w) ∨ A.op = .external w) ∧
      ∀ z w, (∃ d, F d = z ∧ (S d).place F = w) ↔
        Read H f g z w ∨ (e = z ∧ reserve.place p = w) ∨
        (v u = z ∧ { A.place (Fin.append f g) with
          env := ⟨e,j,fun i => (τ i).map (Fin.append f g)⟩ ::
            (A.place (Fin.append f g)).env } = w) := by
  have ip (a : Fin (n+n)) : ∃ z, p z = Fin.append f g a := by
    have get : ∃ v, Read H f g (Fin.append f g a) v := by
      cases a using Fin.addCases with
      | left y => rw [Fin.append_left]; exact ⟨_,.inl ⟨y,rfl,rfl⟩⟩
      | right y => rw [Fin.append_right]; exact ⟨_,.inr ⟨y,rfl,rfl⟩⟩
    obtain ⟨w,hw⟩ := get
    obtain ⟨d,hd,_⟩ := (h.exactRead _ _).mp hw
    exact ⟨d,hd⟩
  have pi (z : Fin N) : ∃ a, Fin.append f g a = p z := by
    rcases (h.exactRead _ _).mpr ⟨z,rfl,rfl⟩ with ⟨a,ha,_⟩ | ⟨a,ha,_⟩
    · exact ⟨Fin.castAdd n a,(Fin.append_left f g a).trans ha⟩
    · exact ⟨Fin.natAdd n a,(Fin.append_right f g a).trans ha⟩
  choose ι ids using ip
  choose σ sids using pi
  have paid := change_index s σ sids
  have equivalent : eval (relabel τ ι) p = eval τ (Fin.append f g) :=
    eval_relabel_of_labels _ _ _ _ ids
  rw [← equivalent] at paid
  have ready := relabel_available links ι ids
  obtain ⟨ok,bd,_⟩ := spawned h.valid paid ready u
  refine ⟨ι,ids,ok,bd,?_,?_⟩
  · intro w
    rw [install_answers,h.tickets]
    rfl
  · intro z w
    have val := (install_last T (A.place ι) j (relabel τ ι) p e (v u)).2
    rw [install,addresses,last_real,Cell.reindex,
      show p ∘ ι = Fin.append f g from funext ids] at val
    have key : (fun i => (relabel τ ι i).map p) = (fun i => (τ i).map (Fin.append f g)) := by
      simp only [relabel,Option.map_map,show p ∘ ι = Fin.append f g from funext ids]
    rw [key] at val
    rw [install,addresses,push_read,push_read,val,← h.exactRead,or_assoc]

end OmegaY.PTO.Gap.Heap.Append

#print axioms OmegaY.PTO.Gap.Heap.Append.merged
#print axioms OmegaY.PTO.Gap.Heap.Append.allocate
#print axioms OmegaY.PTO.Gap.Heap.Append.install_last
#print axioms OmegaY.PTO.Gap.Heap.Append.install_answers
